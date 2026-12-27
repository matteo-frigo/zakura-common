//! Sample a monic irreducible, not just a random monic. A uniform element
//! of E^d conditioned on full degree selects each irreducible d times.
//! Only the auxiliary field used to compute its minimal polynomial is fixed.
use super::{Blake2sTranscript, E, F};
use alloc::{vec, vec::Vec};

/// Exponents other than m, m-1, 1, 0 of the binary pentanomials.
/// Their degrees are odd, so they stay irreducible over E. Both the
/// root and its inverse have relative trace 1 (the two outer coefficients).
fn binary(degree: usize) -> usize {
    match degree {
        9 => 4,
        11 => 3,
        13 => 2,
        17 => 3,
        115 => 13,
        121 => 11,
        199 => 28,
        _ => unreachable!("unsupported auxiliary field"),
    }
}

// Both t and 1/t have absolute trace one in E.
const T: E = E(F::ONE, E::A);

/// Return the low coefficients of a monic degree-d polynomial. Start
/// with the minimal polynomial of t times a binary root. Double the
/// degree by the Q-transform P -> X^m P(X + 1/X). For each root u,
/// X² + uX + 1 is irreducible since Tr(1/u²) = Tr(1/u) = 1.
/// Its roots are reciprocal and both have relative trace u, so the
/// two absolute trace conditions hold at the next step as well.
fn auxiliary(d: usize) -> Vec<E> {
    let m = d >> d.trailing_zeros();
    let mut p = vec![E::ZERO; m + 1];
    let mut power = E::ONE;
    for i in (0..=m).rev() {
        if [m, m - 1, binary(m), 1, 0].contains(&i) {
            p[i] = power;
        }
        power = power * T;
    }
    while p.len() <= d {
        let n = p.len() - 1;
        let mut q = vec![E::ZERO; 2 * n + 1];
        for (i, c) in p.into_iter().enumerate() {
            // Binomial(i,j) is odd exactly for bit subsets of i.
            for j in 0..=i {
                if j & !i == 0 {
                    q[n - i + 2 * j] += c;
                }
            }
        }
        p = q;
    }
    assert_eq!(p.pop(), Some(E::ONE));
    p
}

// Keep each projection contiguous so long dot products can use the
// existing batched F128 kernels. The third plane is for Karatsuba.
#[derive(Default)]
struct Columns([Vec<F>; 3]);

impl Columns {
    fn from(fields: impl IntoIterator<Item = E>) -> Self {
        let mut columns = Self::default();
        for x in fields {
            columns.push(x);
        }
        columns
    }

    fn push(&mut self, x: E) {
        let [a, b, c] = &mut self.0;
        a.push(x.0);
        b.push(x.1);
        c.push(x.0 + x.1);
    }

    fn inner(&self, start: usize, rhs: &Self, offset: usize, len: usize) -> E {
        let [u, v, w] = core::array::from_fn(|i| {
            crate::binary_field::dot(
                &self.0[i][start..start + len],
                &rhs.0[i][offset..offset + len],
            )
        });
        E::product(u, v, w)
    }
}

// Multiply using convolutions. Accumulate the high coefficients of
// the monic division in reverse order, including their contributions
// to each succeeding coefficient. Only the remainder is returned.
fn multiply(a: &Columns, reversed_b: &Columns, modulus: &Columns, d: usize) -> Columns {
    let mut high = Columns::default();
    let mut remainder = Vec::with_capacity(d);
    for i in (0..2 * d - 1).rev() {
        let start = (i + 1).saturating_sub(d);
        let offset = (d - 1).saturating_sub(i);
        let mut c = a.inner(start, reversed_b, offset, d - start - offset);
        // For X^i the known quotient coefficients run from
        // min(i,d-2) down to max(0,i-d+1). The top product coefficient
        // (i=2d-2) has no corrections yet.
        let top = i.min(d - 2);
        let len = top + 1 - start;
        c += high.inner(d - 2 - top, modulus, i - top, len);
        if i >= d {
            high.push(c);
        } else {
            remainder.push(c);
        }
    }
    Columns::from(remainder.into_iter().rev())
}

/// Project the first 2d powers onto the constant coordinate in blocks.
/// A giant step multiplies the *functional* by a^block, so only about
/// sqrt(2d) powers have to be materialized.
fn moments(a: &[E], modulus: &[E]) -> Vec<E> {
    let d = modulus.len();
    let block = (2 * d).isqrt();
    let modulus = Columns::from(modulus.iter().copied());
    let reverse = Columns::from(a.iter().rev().copied());
    let one =
        || Columns::from(core::iter::once(E::ONE).chain(core::iter::repeat_n(E::ZERO, d - 1)));
    let mut powers = vec![one(), Columns::from(a.iter().copied())];
    for i in 2..=block {
        powers.push(multiply(&powers[i - 1], &reverse, &modulus, d));
    }
    let giant = powers.pop().unwrap();
    let mut functional = one();
    let mut moments = Vec::with_capacity(2 * d);
    loop {
        for power in &powers {
            moments.push(functional.inner(0, power, 0, d));
            if moments.len() == 2 * d {
                return moments;
            }
        }
        // Extend L(X^i) through degree 2d-2 using the modulus, then
        // compute the new coordinates L(X^i a^block).
        for i in 0..d - 1 {
            functional.push(functional.inner(i, &modulus, 0, d));
        }
        functional = Columns::from((0..d).map(|i| functional.inner(i, &giant, 0, d)));
    }
}

/// Berlekamp-Massey. A nonzero projection on a field generator has
/// minimal recurrence equal to its minimal polynomial. A proper
/// subfield element gives a shorter recurrence and must be resampled.
fn minimal_polynomial(a: &[E], modulus: &[E]) -> Option<Vec<E>> {
    let sequence = moments(a, modulus);
    let mut current = vec![E::ONE];
    let mut previous = vec![E::ONE];
    let mut shift = 1;
    let mut last = E::ONE;
    let mut length = 0;
    for (n, &value) in sequence.iter().enumerate() {
        let mut discrepancy = value;
        for i in 1..=length {
            discrepancy += current[i] * sequence[n - i];
        }
        if discrepancy == E::ZERO {
            shift += 1;
            continue;
        }
        let scale = discrepancy * last.inverse()?;
        let grow = 2 * length <= n;
        let saved = grow.then(|| current.clone());
        current.resize(current.len().max(previous.len() + shift), E::ZERO);
        for (c, &b) in current[shift..].iter_mut().zip(&previous) {
            *c += scale * b;
        }
        if let Some(saved) = saved {
            previous = saved;
            length = n + 1 - length;
            last = discrepancy;
            shift = 1;
        } else {
            shift += 1;
        }
    }
    (length == a.len()).then_some(())?;
    current.reverse();
    Some(current)
}

pub(super) fn sample(transcript: &mut Blake2sTranscript, d: usize) -> Option<Vec<E>> {
    let modulus = auxiliary(d);
    // Bound work on every transcript. A failed draw is already vanishingly
    // unlikely. A second failure aborts the protocol on both sides.
    for _ in 0..2 {
        let a = super::sample_fields(transcript, d);
        if let Some(g) = minimal_polynomial(&a, &modulus) {
            return Some(g);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reference_product(a: &[E], b: &[E], modulus: &[E]) -> Vec<E> {
        let n = modulus.len();
        let mut c = vec![E::ZERO; 2 * n - 1];
        for (i, &x) in a.iter().enumerate() {
            for (dst, &y) in c[i..].iter_mut().zip(b) {
                *dst += x * y;
            }
        }
        for i in (0..n - 1).rev() {
            let x = c[i + n];
            for (dst, &y) in c[i..].iter_mut().zip(modulus) {
                *dst += x * y;
            }
        }
        c.truncate(n);
        c
    }

    // Check the small binary defining polynomials independently by
    // excluding every possible factor degree up through m/2.
    #[test]
    fn auxiliary_field_constants() {
        fn reduce(mut a: Vec<u8>, b: &[u8]) -> Vec<u8> {
            while a.last() == Some(&0) {
                a.pop();
            }
            while a.len() >= b.len() {
                let start = a.len() - b.len();
                for (c, d) in a[start..].iter_mut().zip(b) {
                    *c ^= *d;
                }
                while a.last() == Some(&0) {
                    a.pop();
                }
            }
            a
        }
        for m in [9, 11, 13, 17, 115, 121, 199] {
            let mut f = vec![0; m + 1];
            for i in [0, 1, binary(m), m - 1, m] {
                f[i] = 1;
            }
            let mut x = vec![0, 1];
            for _ in 1..=m / 2 {
                x = reduce(x.iter().flat_map(|&c| [c, 0]).collect(), &f);
                let mut b = x.clone();
                b.resize(b.len().max(2), 0);
                b[1] ^= 1;
                b = reduce(b, &f);
                let mut a = f.clone();
                while !b.is_empty() {
                    (a, b) = (b.clone(), reduce(a, &b));
                }
                assert_eq!(a, [1]);
            }
        }
        for mut a in [E::A, T.trace(), T.inverse().unwrap().trace()] {
            let mut trace = F::ZERO;
            for _ in 0..128 {
                trace += a;
                a = a.square();
            }
            assert_eq!(trace, F::ONE);
        }
    }

    #[test]
    fn sampled_polynomial_annihilates_the_generator() {
        for d in [11, 13, 18, 22, 121, 136, 199, 230] {
            let modulus = auxiliary(d);
            let mut t = Blake2sTranscript::with_domain("test polynomial");
            let a = super::super::sample_fields(&mut t, d);
            let g = minimal_polynomial(&a, &modulus).unwrap();
            assert_eq!(g.len(), d + 1);
            assert_eq!(g[d], E::ONE);
            let mut value = vec![E::ZERO; d];
            for &c in g.iter().rev() {
                value = reference_product(&value, &a, &modulus);
                value[0] += c;
            }
            assert_eq!(value, vec![E::ZERO; d]);
            value[0] = E::ONE;
            assert!(minimal_polynomial(&value, &modulus).is_none());
        }
    }
}
