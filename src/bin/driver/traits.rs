//! Optional usage audit. These observations are deliberately separate from
//! visibility edges: an impl body is a conservative root, not a call to itself.

use super::{DefId, DefKind, Definition, DefinitionKind, LocalDefId, TyCtxt, hir, source_span, ty};
use rustc_middle::traits::ImplSource;
use rustc_middle::ty::TypeVisitableExt;
use rustc_middle::ty::print::PrintTraitRefExt;
use std::collections::HashSet;

// Compiler language items can be invoked without an observable call site.
// Clone is also needed by Copy, which is covered by the supertrait check.
fn supported_trait(tcx: TyCtxt<'_>, trait_id: DefId) -> bool {
    tcx.as_lang_item(trait_id).is_none() || tcx.lang_items().clone_trait() == Some(trait_id)
}

pub(super) fn classify(tcx: TyCtxt<'_>, local: LocalDefId, definition: &mut Definition) {
    let did = local.to_def_id();
    let span = tcx.def_span(did);
    match tcx.def_kind(did) {
        DefKind::AssocFn if tcx.trait_of_assoc(did).is_some() && !span.from_expansion() => {
            definition.kind = DefinitionKind::TraitMethod;
        }
        DefKind::Impl { of_trait: true } => {
            let reference = tcx
                .impl_trait_ref(did)
                .instantiate_identity()
                .skip_norm_wip();
            let trait_id = reference.def_id;
            // Avoid compiler-driven dispatch (e.g. Drop), markers and blanket impls.
            if !supported_trait(tcx, trait_id)
                || tcx.impl_polarity(did) != ty::ImplPolarity::Positive
                || !matches!(reference.self_ty().kind(), ty::Adt(..))
                || !tcx
                    .associated_items(trait_id)
                    .in_definition_order()
                    .any(ty::AssocItem::is_fn)
            {
                return;
            }
            if span.from_expansion() {
                if !tcx.is_automatically_derived(did) || span.source_callsite().is_dummy() {
                    return;
                }
                definition.span = Some(source_span(tcx, span.source_callsite()));
            }
            definition.kind = DefinitionKind::TraitImpl;
            definition.name = format!(
                "impl {} for {}",
                reference.print_only_trait_path(),
                reference.self_ty()
            );
        }
        _ => {}
    }
}

// Match an impl's type parameter to a direct component of the observed
// self type. Recursion on these components strictly decreases the type size.
fn direct_argument<'tcx>(
    pattern: ty::Ty<'tcx>,
    concrete: ty::Ty<'tcx>,
    parameter: ty::Ty<'tcx>,
) -> Option<ty::Ty<'tcx>> {
    if !matches!(parameter.kind(), ty::Param(_)) {
        return None;
    }
    match (*pattern.kind(), *concrete.kind()) {
        (ty::Adt(_, params), ty::Adt(_, args)) => params
            .iter()
            .position(|arg| arg.as_type() == Some(parameter))
            .map(|index| args.type_at(index)),
        (ty::Ref(_, param, _), ty::Ref(_, element, _))
        | (ty::Slice(param), ty::Slice(element))
        | (ty::Array(param, _), ty::Array(element, _)) => (param == parameter).then_some(element),
        (ty::Tuple(params), ty::Tuple(elements)) => params
            .iter()
            .position(|param| param == parameter)
            .map(|index| elements[index]),
        _ => None,
    }
}

#[derive(Default)]
pub(super) struct Uses<'tcx> {
    // Include trait arguments: e.g. From<A> and From<B> have different obligations.
    resolved: HashSet<ty::TraitRef<'tcx>>,
    // Repeated components of nested tuples can otherwise multiply the
    // work at every level. These recursive queries have no trait arguments.
    followed_bounds: HashSet<(DefId, ty::Ty<'tcx>)>,
    pub(super) targets: HashSet<DefId>,
}

impl<'tcx> Uses<'tcx> {
    pub(super) fn observe_declaration(&mut self, tcx: TyCtxt<'tcx>, local: LocalDefId) {
        let did = local.to_def_id();
        match tcx.def_kind(did) {
            DefKind::Impl { of_trait: true } => {
                let reference = tcx
                    .impl_trait_ref(did)
                    .instantiate_identity()
                    .skip_norm_wip();
                for parent in ty::elaborate::supertrait_def_ids(tcx, reference.def_id) {
                    if parent != reference.def_id {
                        self.observe_impl(tcx, parent, reference.self_ty(), None);
                    }
                }
            }
            DefKind::AssocTy => {
                if let Some(item) = tcx.trait_item_of(did) {
                    self.observe_bounds(
                        tcx,
                        item,
                        tcx.type_of(did).instantiate_identity().skip_norm_wip(),
                    );
                }
            }
            DefKind::AssocFn => {
                // A concrete return type refining a trait's `-> impl Bound`
                // must satisfy Bound even if no method on the result is called.
                let Some(method) = tcx.trait_item_of(did) else {
                    return;
                };
                let output = |id| {
                    tcx.fn_sig(id)
                        .instantiate_identity()
                        .skip_norm_wip()
                        .skip_binder()
                        .output()
                };
                if let ty::Alias(
                    _,
                    ty::AliasTy {
                        kind: ty::Projection { def_id },
                        ..
                    },
                ) = *output(method).kind()
                    && tcx.is_impl_trait_in_trait(def_id)
                {
                    self.observe_bounds(tcx, def_id, output(did));
                }
            }
            DefKind::OpaqueTy => {
                // Required trait methods have no hidden type to query.
                if let hir::OpaqueTyOrigin::FnReturn { parent, .. }
                | hir::OpaqueTyOrigin::AsyncFn { parent, .. } = tcx.local_opaque_ty_origin(local)
                    && tcx.hir_maybe_body_owned_by(parent).is_none()
                {
                    return;
                }
                let hidden = tcx.type_of(did).instantiate_identity().skip_norm_wip();
                self.observe_bounds(tcx, did, hidden);
            }
            _ => {}
        }
    }

    fn observe_bounds(&mut self, tcx: TyCtxt<'tcx>, item: DefId, concrete: ty::Ty<'tcx>) {
        for &(clause, _) in tcx.explicit_item_bounds(item).skip_binder() {
            if let Some(bound) = clause.as_trait_clause() {
                self.observe_impl(tcx, bound.skip_binder().trait_ref.def_id, concrete, None);
            }
        }
    }

    fn observe_impl(
        &mut self,
        tcx: TyCtxt<'tcx>,
        trait_id: DefId,
        ty: ty::Ty<'tcx>,
        trait_args: Option<ty::GenericArgsRef<'tcx>>,
    ) {
        // From itself is a language item, but its selected impl can require
        // another trait, including through Into and the desugaring of `?`.
        if !supported_trait(tcx, trait_id) && tcx.lang_items().from_trait() != Some(trait_id) {
            return;
        }
        // Tuple and closure Clone implementations are built into rustc.
        // There is no impl item whose predicates we could instantiate.
        if tcx.lang_items().clone_trait() == Some(trait_id) {
            match *ty.kind() {
                ty::Tuple(elements) => {
                    for element in elements {
                        self.follow_bound(tcx, trait_id, element);
                    }
                    return;
                }
                ty::Closure(_, args) => {
                    self.follow_bound(tcx, trait_id, args.as_closure().tupled_upvars_ty());
                    return;
                }
                _ => {}
            }
        }
        let reference = trait_args
            .map(|args| ty::TraitRef::new_from_args(tcx, trait_id, args))
            .or_else(|| {
                (tcx.generics_of(trait_id).count() == 1)
                    .then(|| ty::TraitRef::new(tcx, trait_id, [ty]))
            });
        if let Some(reference) = reference
            && !reference.has_non_region_param()
            && !reference.has_escaping_bound_vars()
            && !reference.has_infer()
            && !reference.has_placeholders()
        {
            let env = ty::TypingEnv::fully_monomorphized();
            if let Ok(reference) =
                tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(reference))
            {
                if !self.resolved.insert(reference) {
                    return;
                }
                if let Ok(ImplSource::UserDefined(selected)) =
                    tcx.codegen_select_candidate(env.as_query_input(reference))
                {
                    self.targets.insert(selected.impl_def_id);
                    self.observe_predicates(tcx, selected.impl_def_id, selected.args);
                    return;
                }
            }
        }
        // For generic or ambiguous calls, keep the conservative structural match.
        if !matches!(
            ty.kind(),
            ty::Adt(..) | ty::Array(..) | ty::Tuple(..) | ty::Ref(..) | ty::Slice(..)
        ) {
            return;
        }
        for candidate in tcx.non_blanket_impls_for_ty(trait_id, ty) {
            let raw = tcx.impl_trait_ref(candidate).instantiate_identity();
            // Array lengths in impl headers can be unevaluated constants.
            // Compare their values before considering the impl's bounds.
            let implementation = if matches!(ty.kind(), ty::Array(..)) {
                tcx.try_normalize_erasing_regions(
                    ty::TypingEnv::non_body_analysis(tcx, candidate),
                    raw,
                )
                .unwrap_or_else(|_| raw.skip_norm_wip())
            } else {
                raw.skip_norm_wip()
            };
            let pattern = implementation.self_ty();
            let overlap = ty::DeepRejectCtxt::relate_infer_infer(tcx);
            if !trait_args.map_or_else(
                || overlap.types_may_unify(ty, pattern),
                |args| overlap.args_may_unify(args, implementation.args),
            ) {
                continue;
            }
            self.targets.insert(candidate);
            if matches!(ty.kind(), ty::Adt(_, args) if args.is_empty()) {
                continue;
            }
            // Follow only bounds that the matching impl actually requires.
            // For example, [T; 0]: Default has no T: Default requirement.
            for &(clause, _) in tcx.clauses_of(candidate).clauses {
                let Some(bound) = clause.as_trait_clause() else {
                    continue;
                };
                let reference = bound.skip_binder().trait_ref;
                if let Some(argument) = direct_argument(pattern, ty, reference.self_ty()) {
                    self.follow_bound(tcx, reference.def_id, argument);
                }
            }
        }
    }

    fn follow_bound(&mut self, tcx: TyCtxt<'tcx>, trait_id: DefId, argument: ty::Ty<'tcx>) {
        if self.followed_bounds.insert((trait_id, argument)) {
            self.observe_impl(tcx, trait_id, argument, None);
        }
    }

    fn observe_item(&mut self, tcx: TyCtxt<'tcx>, item: DefId, args: ty::GenericArgsRef<'tcx>) {
        if let Some(trait_id) = tcx.trait_of_assoc(item) {
            self.targets.insert(item);
            let reference = ty::TraitRef::from_assoc(tcx, trait_id, args);
            self.observe_impl(tcx, trait_id, reference.self_ty(), Some(reference.args));
        } else if let Some(method) = tcx.trait_item_of(item) {
            self.targets.insert(method);
            self.targets.insert(tcx.parent(item));
        }
        self.observe_predicates(tcx, item, args);
    }

    pub(super) fn observe_predicates(
        &mut self,
        tcx: TyCtxt<'tcx>,
        item: DefId,
        args: ty::GenericArgsRef<'tcx>,
    ) {
        // A bound alone needs the impl, even if the generic body never calls
        // a method. Instantiate at the use site, including external functions.
        if !args.is_empty() {
            for (clause, _) in tcx.clauses_of(item).instantiate(tcx, args) {
                if let Some(bound) = clause.skip_norm_wip().as_trait_clause() {
                    let reference = bound.skip_binder().trait_ref;
                    self.observe_impl(
                        tcx,
                        reference.def_id,
                        reference.self_ty(),
                        Some(reference.args),
                    );
                }
            }
        }
    }

    pub(super) fn observe_expr(
        &mut self,
        tcx: TyCtxt<'tcx>,
        results: &'tcx ty::TypeckResults<'tcx>,
        expr: &'tcx hir::Expr<'tcx>,
    ) {
        if let Some(item) = results.type_dependent_def_id(expr.hir_id)
            && matches!(tcx.def_kind(item), DefKind::AssocFn | DefKind::AssocConst)
        {
            self.observe_item(tcx, item, results.node_args(expr.hir_id));
        } else if let ty::FnDef(item, args) = *results.expr_ty(expr).kind() {
            // Includes fully-qualified paths and function pointer references.
            self.observe_item(tcx, item, args.skip_binder());
        }
        // A conversion to a trait object requires an impl even if there are no calls.
        let mut source = results.expr_ty(expr);
        for adjustment in results.expr_adjustments(expr) {
            let target = adjustment.target;
            self.observe_coercion(tcx, source, target);
            source = target;
        }
    }

    fn observe_coercion(&mut self, tcx: TyCtxt<'tcx>, source: ty::Ty<'tcx>, target: ty::Ty<'tcx>) {
        match (*source.kind(), *target.kind()) {
            (_, ty::Dynamic(predicates, _)) => {
                if let Some(principal) = predicates.principal() {
                    let reference = principal.with_self_ty(tcx, source).skip_binder();
                    self.observe_impl(tcx, reference.def_id, source, Some(reference.args));
                }
            }
            (ty::Ref(_, a, _) | ty::RawPtr(a, _), ty::Ref(_, b, _) | ty::RawPtr(b, _)) => {
                self.observe_coercion(tcx, a, b);
            }
            (ty::Adt(a, from), ty::Adt(b, to)) if a == b => {
                for (src, dst) in from.types().zip(to.types()) {
                    if src != dst {
                        self.observe_coercion(tcx, src, dst);
                    }
                }
            }
            _ => {}
        }
    }
}
