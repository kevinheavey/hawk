pub trait Render {
    fn required(&self);
    fn provided(&self) {}
    fn generic(&self) {}
    fn dynamic(&self) {}
    fn qualified(&self) {}
    fn pointer(&self) {}
    fn tested(&self) {}
}

pub struct Direct;
pub struct Generic;
pub struct Dynamic;
pub struct Unused;

impl Render for Direct {
    fn required(&self) {}
}

impl Render for Generic {
    fn required(&self) {}
}

impl Render for Dynamic {
    fn required(&self) {}
}

impl Render for Unused {
    fn required(&self) {}
}

#[derive(Default)]
pub struct Derived;

pub struct Manual;
impl Default for Manual {
    fn default() -> Self {
        Manual
    }
}

#[derive(Default)]
pub struct Inferred;
#[derive(Default)]
pub struct Bound;
#[derive(Default)]
pub struct Unwrapped;
#[derive(Default)]
pub struct Field;
#[derive(Default)]
pub struct Outer(pub Field);
#[derive(Default)]
pub struct Tested;

pub struct Explicit;
impl Default for Explicit {
    fn default() -> Self {
        Explicit
    }
}

impl Drop for Unused {
    fn drop(&mut self) {}
}

#[test]
fn test_only() {
    Direct.tested();
    let _ = Tested::default();
}

#[derive(Default)]
pub struct Wrapped;
#[derive(Default)]
pub struct Wrapper<T>(pub T);

#[derive(Default)]
pub struct Parent;
pub trait Child: Default {}
impl Child for Parent {}

#[derive(Default)]
pub struct Hidden;
pub fn make_hidden() -> impl Default {
    Hidden
}

pub trait Convert<T> {
    fn convert(&self, value: T);
}
impl Convert<u8> for Direct {
    fn convert(&self, _: u8) {}
}
impl Convert<u16> for Direct {
    fn convert(&self, _: u16) {}
}

#[derive(Clone, Copy)]
pub struct Copyable;
