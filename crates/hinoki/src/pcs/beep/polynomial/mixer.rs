//! Physical message (r, w + Cr) and dual weights (C^t l, l).
//! C[i,j] = a[i+j] + X^i b[i+j]. All indices here are base-field words.
use super::{F, PAD_WORDS, Seed};
#[cfg(test)]
use crate::binary_field::dot;
use crate::multicore::{TheBestReduce, join, prelude::*};
use alloc::{vec, vec::Vec};

fn stream(seed: &Seed, label: u8, n: usize) -> Vec<F> {
    let mut hash = crate::suite::domain("Hinoki two-convolution mixer v1");
    hash.update(seed).update(&[label]);
    let mut bytes = vec![[0; 16]; n + PAD_WORDS - 1];
    crate::suite::expand(&hash).fill(bytes.as_flattened_mut());
    bytes.into_iter().map(F::from_bytes).collect()
}

// Each square Hankel block H[i,j] = a[i+j] has a fast factorization.
// For a Vandermonde matrix V on 2p distinct points, V^T u = (a,*)
// means a[k] = sum_x u[x] x^k for k < 2p-1. Thus
//
//     H b = first_p V^T (u .* V (b,0)).
//
// The blocks are symmetric. For the transpose we can accumulate their
// transformed products before applying V^T once. For the other direction
// all the blocks share V (pads,0). The XOF streams are unchanged.
// The compact mask need not be a power of two. Embed each rectangular
// Hankel block in a square block and zero-extend the pad vector for the
// FFT. Only PAD_WORDS coordinates enter the commitment or its dual.
const SIDE: usize = PAD_WORDS.next_power_of_two();
const WIDTH: usize = 2 * SIDE;
const LOG: usize = WIDTH.ilog2() as usize;

// A Cantor basis for the internal convolution only. D(x) = x²+x,
// D^127(a) = Tr(a) = 1, so b_i = D^(127-i)(a) satisfies D(b_i) = b_(i-1).
// The normalized subspace polynomial of level i is exactly D^i.
// Its value at block j's origin is the Cantor point of index 2j.
fn twiddles() -> Vec<F> {
    let mut b = super::E::A;
    let mut basis = [F::ZERO; LOG];
    for i in (0..128).rev() {
        if i < LOG {
            basis[i] = b;
        }
        b = b.square() + b;
    }
    let mut table = vec![F::ZERO; SIDE];
    for (i, &delta) in basis[1..].iter().enumerate() {
        for j in 0..1 << i {
            table[j + (1 << i)] = table[j] + delta;
        }
    }
    table
}

// V = FFT * B. B is monomial -> novel basis conversion by successive
// divisions by D^i. Its lower terms X^(2^j) have coefficient binom(i,j)
// mod 2. Each XOR transposes by swapping source and destination, and
// inverts by reversing the traversal. All offsets span at least half the
// high part, so the operations within either half can run in parallel.
fn basis_step<const TRANSPOSE: bool>(v: &mut [F], i: usize, reverse: bool) {
    let m = 1 << i;
    let half = m / 2;
    for part in 0..2 {
        let offset = if reverse {
            part * half
        } else {
            (1 - part) * half
        };
        let mut j = i;
        while j != 0 {
            j = (j - 1) & i;
            for block in v.chunks_exact_mut(2 * m) {
                let (before, after) = block.split_at_mut(m + offset);
                let dst = &mut before[(1 << j) + offset..][..half];
                for (a, b) in dst.iter_mut().zip(&mut after[..half]) {
                    if TRANSPOSE {
                        *b += *a;
                    } else {
                        *a += *b;
                    }
                }
            }
        }
    }
}

// The usual additive FFT butterfly is (u,v) -> (u+tv, u+(t+1)v).
// Apply its transpose or inverse transpose, with matching stage order.
fn dual<const INVERSE: bool>(v: &mut [F], twiddles: &[F]) {
    if INVERSE {
        for i in (1..LOG).rev() {
            basis_step::<true>(v, i, false);
        }
    }
    for level in 0..LOG {
        let i = if INVERSE { LOG - 1 - level } else { level };
        for (block, &t) in v.chunks_exact_mut(2 << i).zip(twiddles) {
            let (low, high) = block.split_at_mut(1 << i);
            for (a, b) in low.iter_mut().zip(high) {
                if INVERSE {
                    *b += *a * t;
                    *a += *b;
                } else {
                    *a += *b;
                    *b += *a * t;
                }
            }
        }
    }
    if !INVERSE {
        for i in 1..LOG {
            basis_step::<true>(v, i, true);
        }
    }
}

fn evaluate(input: &[F], twiddles: &[F]) -> Vec<F> {
    let mut v = vec![F::ZERO; WIDTH];
    v[..input.len()].copy_from_slice(input);
    for i in (1..LOG - 1).rev() {
        basis_step::<false>(&mut v[..SIDE], i, false);
    }
    for i in (0..LOG).rev() {
        for (block, &t) in v.chunks_exact_mut(2 << i).zip(twiddles) {
            let (low, high) = block.split_at_mut(1 << i);
            for (a, b) in low.iter_mut().zip(high) {
                *a += *b * t;
                *b += *a;
            }
        }
    }
    v
}

// Consecutive blocks share moments, but each FFT has independent scratch.
fn moments(seed: &Seed, label: u8, rows: usize) -> Vec<F> {
    let mut a = stream(seed, label, rows);
    a.resize(rows.next_multiple_of(SIDE) + SIDE, F::ZERO);
    a
}

fn block(a: &[F], start: usize, twiddles: &[F]) -> Vec<F> {
    let mut u = a[start..start + WIDTH].to_vec();
    dual::<true>(&mut u, twiddles);
    u
}

fn apply(seed: &Seed, label: u8, pads: &[F], rows: usize, twiddles: &[F]) -> Vec<F> {
    let a = moments(seed, label, rows);
    let chunks: Vec<_> = (0..rows.div_ceil(SIDE))
        .into_par_iter()
        .map(|i| {
            let mut u = block(&a, i * SIDE, twiddles);
            crate::binary_field::mul_assign_slice(&mut u, pads);
            dual::<false>(&mut u, twiddles);
            u.truncate((rows - i * SIDE).min(SIDE));
            u
        })
        .collect();
    chunks.concat()
}

fn add(mut a: Vec<F>, b: Vec<F>) -> Vec<F> {
    for (x, y) in a.iter_mut().zip(b) {
        *x += y;
    }
    a
}

fn transpose(seed: &Seed, label: u8, weights: &[F], twiddles: &[F]) -> Vec<F> {
    let a = moments(seed, label, weights.len());
    (0..weights.len().div_ceil(SIDE))
        .into_par_iter()
        .map(|i| {
            let start = i * SIDE;
            let end = weights.len().min(start + SIDE);
            let mut u = block(&a, start, twiddles);
            let values = evaluate(&weights[start..end], twiddles);
            crate::binary_field::mul_assign_slice(&mut u, &values);
            u
        })
        .the_best_reduce(|| vec![F::ZERO; WIDTH], add)
}

fn scale(values: &mut [F]) {
    let mut omega = F::ONE;
    for v in values {
        *v *= omega;
        omega = omega.mul_by_x();
    }
}

pub(super) fn mask(logical: &[F], mut pads: Vec<F>, seed: &Seed, words: usize) -> Vec<F> {
    let t = twiddles();
    let eval = evaluate(&pads, &t);
    let (a, mut b) = join(
        || apply(seed, 0, &eval, logical.len(), &t),
        || apply(seed, 1, &eval, logical.len(), &t),
    );
    scale(&mut b);
    pads.reserve(words - PAD_WORDS);
    pads.extend(logical.iter().zip(a).zip(b).map(|((&w, x), y)| w + x + y));
    pads.resize(words, F::ZERO);
    pads
}

pub(super) fn extend(weights: &[F], seed: &Seed, words: usize) -> Vec<F> {
    let t = twiddles();
    let (a, b) = join(
        || transpose(seed, 0, weights, &t),
        || {
            let mut scaled = weights.to_vec();
            scale(&mut scaled);
            transpose(seed, 1, &scaled, &t)
        },
    );
    let mut result = add(a, b);
    dual::<false>(&mut result, &t);
    result.truncate(PAD_WORDS);
    result.extend_from_slice(weights);
    result.resize(words, F::ZERO);
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn powers_distinct_over_the_largest_profile() {
        let mut x = F::ONE;
        for _ in 0..(1 << 17) {
            x = x.mul_by_x();
            assert_ne!(x, F::ONE);
        }
    }

    #[test]
    fn both_directions_match_the_matrix() {
        let seed = [8; 32];
        let n = SIDE + 3;
        let a = stream(&seed, 0, n);
        let b = stream(&seed, 1, n);
        let w = &a[..n];
        let pads = b[..PAD_WORDS].to_vec();
        let words = n + PAD_WORDS + 1;
        let masked = mask(w, pads.clone(), &seed, words);
        let weights = extend(w, &seed, words);
        assert_eq!(dot(&masked, &weights), dot(w, w));
        for i in [
            0,
            1,
            31,
            32,
            PAD_WORDS - 1,
            PAD_WORDS,
            SIDE - 1,
            SIDE,
            n - 1,
        ] {
            let omega = F::from_bits(2).pow(i as u128);
            let entry = |j| a[i + j] + omega * b[i + j];
            let expected = (0..PAD_WORDS).fold(w[i], |s, j| s + entry(j) * pads[j]);
            assert_eq!(masked[PAD_WORDS + i], expected);
        }
        for j in [0, 1, 31, 32, PAD_WORDS - 1] {
            let mut expected = F::ZERO;
            let mut x = F::ONE;
            for i in 0..n {
                expected += (a[i + j] + x * b[i + j]) * w[i];
                x = x.mul_by_x();
            }
            assert_eq!(weights[j], expected);
        }
    }
}
