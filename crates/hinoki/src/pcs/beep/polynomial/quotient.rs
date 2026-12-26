//! Compute sum h_i f_i by additive FFT. Only the small challenges,
//! the one product sum and its quotient change coefficient basis.
use super::{Challenge, E, F, LANES, NovelBasis, dot};
use alloc::{vec, vec::Vec};

/// At level i the high half multiplies S_i / norm, where S_i is monic
/// and linearized. In-place polynomial division runs from high to low.
/// Reverse the order for multiplication so no input is clobbered.
fn convert(values: &mut [E], levels: &[(Vec<F>, F, F)], to_novel: bool) {
    let Some(((coeffs, norm, inv), lower)) = levels.split_last() else {
        return;
    };
    let half = values.len() / 2;
    if !to_novel {
        for part in values.chunks_exact_mut(half) {
            convert(part, lower, false);
        }
    }
    for offset in 0..half {
        let i = if to_novel { half - 1 - offset } else { offset };
        let high = values[half + i];
        let factor = if to_novel { high } else { high * *inv };
        for (bit, &c) in coeffs[..lower.len()].iter().enumerate() {
            values[i + (1 << bit)] += factor * c;
        }
        values[half + i] = if to_novel { high * *norm } else { factor };
    }
    if to_novel {
        for part in values.chunks_exact_mut(half) {
            convert(part, lower, true);
        }
    }
}

fn interpolate(values: &mut [E], twiddles: &[Vec<F>]) {
    for (i, table) in twiddles.iter().enumerate() {
        for (block, &twiddle) in values.chunks_exact_mut(2 << i).zip(table) {
            let (left, right) = block.split_at_mut(1 << i);
            for (x, y) in left.iter_mut().zip(right) {
                *y += *x;
                *x += *y * twiddle;
            }
        }
    }
}

impl Challenge {
    /// Return R in monomials and Z in the commitment basis. The table
    /// of f_i is padded independently of the committed zero suffix.
    pub(super) fn divide(&self, message: &[F], k: usize) -> (Vec<E>, Vec<E>) {
        let d = self.g.len() - 1;
        let n = (k + d - 1).next_power_of_two();
        let log = n.ilog2() as usize;
        let basis = NovelBasis::new(log);
        let levels = basis.subspace_polynomials();
        let twiddles = basis.twiddles(log);
        let mut f = message[..2 * LANES * k].to_vec();
        f.resize(2 * LANES * n, F::ZERO);
        let mut h = vec![F::ZERO; f.len()];
        for (lane, coeffs) in self.h.iter().enumerate() {
            let mut poly = coeffs.clone();
            poly.resize(d.next_power_of_two(), E::ZERO);
            convert(
                &mut poly,
                &levels[..d.next_power_of_two().ilog2() as usize],
                true,
            );
            for (row, c) in h.chunks_exact_mut(2 * LANES).zip(poly) {
                row[2 * lane..2 * lane + 2].copy_from_slice(&c.words());
            }
        }
        basis.evaluate_coset(&mut f, 2 * LANES, F::ZERO, &twiddles);
        basis.evaluate_coset(&mut h, 2 * LANES, F::ZERO, &twiddles);
        let mut sum: Vec<_> = f
            .as_chunks::<2>()
            .0
            .as_chunks::<LANES>()
            .0
            .iter()
            .zip(h.as_chunks::<2>().0.as_chunks::<LANES>().0)
            .map(|(row, weights)| dot(&row.map(E::pair), &weights.map(E::pair)))
            .collect();
        interpolate(&mut sum, &twiddles);
        convert(&mut sum, &levels, false);

        // Monic long division. Degree <= k+d-2 gives a zero last
        // quotient coefficient even when k isn't a power of two.
        let mut quotient = vec![E::ZERO; k.next_power_of_two()];
        for i in (0..k - 1).rev() {
            let high = sum[i + d];
            quotient[i] = high;
            for (c, &g) in sum[i..i + d].iter_mut().zip(&self.g) {
                *c += high * g;
            }
        }
        sum.truncate(d);
        convert(
            &mut quotient,
            &levels[..k.next_power_of_two().ilog2() as usize],
            true,
        );
        quotient.truncate(k);
        (sum, quotient)
    }
}
