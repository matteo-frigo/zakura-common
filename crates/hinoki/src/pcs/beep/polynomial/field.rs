//! E = F[β]/(β² + β + X¹²⁷). Coordinates are always low word first.
use super::F;
use crate::binary_field::ProductSum;
use core::ops::{Add, AddAssign, Mul};

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(super) struct E(pub F, pub F);

impl E {
    pub const A: F = F::from_bits(1 << 127);
    pub const ZERO: Self = Self(F::ZERO, F::ZERO);
    pub const ONE: Self = Self(F::ONE, F::ZERO);

    pub fn pair([x, y]: [F; 2]) -> Self {
        Self(x, y)
    }

    // Tr((x + βy) * weight(u,v)) = ux + vy.
    pub fn weight([u, v]: [F; 2]) -> Self {
        Self(u + v, u)
    }

    pub fn words(self) -> [F; 2] {
        [self.0, self.1]
    }

    pub fn trace(self) -> F {
        self.1
    }

    pub fn encode(self) -> [u8; 32] {
        let mut bytes = [0; 32];
        let (lo, hi) = bytes.split_at_mut(16);
        lo.copy_from_slice(&self.0.to_bytes());
        hi.copy_from_slice(&self.1.to_bytes());
        bytes
    }

    pub fn decode(bytes: [u8; 32]) -> Self {
        let (low, high) = bytes.split_at(16);
        Self(
            F::from_bytes(low.try_into().unwrap()),
            F::from_bytes(high.try_into().unwrap()),
        )
    }

    pub fn inverse(self) -> Option<Self> {
        let conjugate = Self(self.0 + self.1, self.1);
        let norm = self.0 * conjugate.0 + Self::A * self.1.square();
        (norm != F::ZERO).then(|| conjugate * norm.inverse())
    }

    pub(super) fn product(low: F, high: F, cross: F) -> Self {
        Self(low + Self::A * high, low + cross)
    }
}

impl Add for E {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self(self.0 + rhs.0, self.1 + rhs.1)
    }
}

impl AddAssign for E {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Mul<F> for E {
    type Output = Self;
    fn mul(self, rhs: F) -> Self {
        Self(self.0 * rhs, self.1 * rhs)
    }
}

impl Mul for E {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self::product(
            self.0 * rhs.0,
            self.1 * rhs.1,
            (self.0 + self.1) * (rhs.0 + rhs.1),
        )
    }
}

/// Defer the three binary-field reductions until the end of the sum.
pub(super) fn dot(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    let [mut low, mut high, mut cross] = <[ProductSum; 3]>::default();
    for (&x, &y) in a.iter().zip(b) {
        low.add(x.0, y.0);
        high.add(x.1, y.1);
        cross.add(x.0 + x.1, y.0 + y.1);
    }
    E::product(low.sum(), high.sum(), cross.sum())
}
