use library::*;

fn generic<T: Render>(value: T) {
    value.generic();
}

fn dynamic(value: &dyn Render) {
    value.dynamic();
}

fn requires_default<T: Default>() {}

fn main() {
    generic(Generic);
    Direct.convert(1u8);
    dynamic(&Dynamic);
    <Direct as Render>::qualified(&Direct);
    let _: fn(&Direct) = Direct::pointer;
    let _: Inferred = Default::default();
    requires_default::<Bound>();
    let _ = None::<Unwrapped>.unwrap_or_default();
    let _ = Outer::default();
    let _ = Wrapper::<Wrapped>::default();
    let _ = Explicit::default();
    let _ = (Manual, Derived, Unused);
}
