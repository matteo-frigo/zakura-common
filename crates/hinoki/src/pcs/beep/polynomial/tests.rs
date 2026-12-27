use super::*;

#[test]
fn paired_trace_and_arithmetic() {
    let mut t = Blake2sTranscript::with_domain("field test");
    for &[x, y, u, v] in t.fields(128).as_chunks().0 {
        let a = E(x, y);
        let b = E::weight([u, v]);
        assert_eq!(E::decode(a.encode()), a);
        assert_eq!((a * b).trace(), x * u + y * v);
        assert_eq!(a * a.inverse().unwrap(), E::ONE);
        assert_eq!(
            a * E(u, v),
            E(x * u + E::A * (y * v), x * v + y * u + y * v)
        );
    }
    assert_eq!(E::ZERO.inverse(), None);
}

#[test]
fn payment_profiles_and_wire_sizes() {
    for (log, data, expanded, k, views, fixed) in [
        (16, 61_609, false, [2032, 127], 1769, 29_648),
        (17, 99_985, false, [3232, 202], 2027, 33_712),
        (16, 61_609, true, [2032, 127], 1617, 27_024),
        (17, 99_931, true, [3232, 202], 1911, 31_664),
    ] {
        let p = PolynomialPolicy::new(log, data, expanded).unwrap();
        assert_eq!(p.layers.map(|l| l.k), k);
        assert_eq!(p.views(), views);
        let [a, b] = p.layers;
        assert_eq!(a.code().lanes(), 32);
        assert_eq!(b.code().lanes(), 32);
        assert_eq!(a.code().positions(), 1 << (log + 1 + usize::from(expanded)));
        assert_eq!(
            b.code().positions(),
            1 << (log - 1 + 2 * usize::from(expanded))
        );
        assert_eq!(fixed, views * 16 + 96 + (a.queries + b.queries) * 32);
        let (mut min, mut max) = (0, 0);
        for l in p.layers {
            let (lo, hi) = commitment::sibling_bounds(l.queries, l.code().positions());
            min += lo;
            max += hi;
        }
        let body = fixed - 64 - p.binding_bytes();
        for n in [min, max] {
            assert!(p.accepts_proof_len(body + n * 32));
        }
        for n in [min - 1, max + 1] {
            assert!(!p.accepts_proof_len(body + n * 32));
        }
        assert!(!p.accepts_proof_len(body + min * 32 + 1));
        assert!(PolynomialPolicy::new(log, data + 1, expanded).is_none());
    }
}

// Check the quotient identity directly, at sites outside the FFT used
// for division, independently of the sumcheck and Merkle transcripts.
#[test]
fn quotient_identity() {
    let mut t = Blake2sTranscript::with_domain("quotient test");
    for (k, d) in [
        (127, 11),
        (202, 18),
        (2032, 121),
        (3232, 199),
        (127, 13),
        (202, 22),
        (2032, 136),
        (3232, 230),
    ] {
        let message = t.fields(2 * LANES * k);
        let challenge = Challenge::sample(&mut t, d).unwrap();
        let (r, z) = challenge.divide(&message, k);
        assert_eq!(z.last(), Some(&E::ZERO));
        let log = k.next_power_of_two().ilog2() as usize;
        let basis = NovelBasis::new(log);
        for x in [F::ZERO, F::ONE, t.field(), t.field()] {
            let w = basis.at(log, x);
            let mut row = [E::ZERO; LANES];
            for (m, &weight) in message.chunks_exact(2 * LANES).zip(&w) {
                for (lane, &pair) in row.iter_mut().zip(m.as_chunks().0) {
                    *lane += E::pair(pair) * weight;
                }
            }
            let sum = row
                .iter()
                .zip(&challenge.h)
                .fold(E::ZERO, |s, (&v, h)| s + v * evaluate(h, x));
            let q = z.iter().zip(w).fold(E::ZERO, |s, (&v, b)| s + v * b);
            assert_eq!(sum, evaluate(&challenge.g, x) * q + evaluate(&r, x));
        }
    }
}

#[test]
fn terminal_omits_first_nonzero_at_each_site() {
    let mut t = Blake2sTranscript::with_domain("lane test");
    let words = t.fields(2 * LANES);
    let row: [E; LANES] = core::array::from_fn(|i| E(words[2 * i], words[2 * i + 1]));
    for omit in 0..LANES {
        let mut eq = Equation {
            g: E::ONE,
            r: E::ONE,
            c: [E::ZERO; LANES],
        };
        eq.c[omit..].fill(E(F::ONE, F::ONE));
        let y = dot(&eq.c, &row) + eq.r;
        let mut tx = Transcript::with_domain(Wire::Prove(vec![]), OPENING);
        assert_eq!(tx.terminal_row(&eq, y, Some(&words)), Some(row));
        let expected = tx.challenge();
        let Wire::Prove(bytes) = tx.wire else {
            unreachable!()
        };
        assert_eq!(bytes.len(), (LANES - 1) * 32);
        let mut rx = Transcript::with_domain(Wire::Verify(&bytes), OPENING);
        assert_eq!(rx.terminal_row(&eq, y, None), Some(row));
        assert_eq!(expected, rx.challenge());
        eq.c.fill(E::ZERO);
        assert!(rx.terminal_row(&eq, y, None).is_none());
    }
}

#[test]
fn authenticates_both_levels_and_rejects_edits() {
    // A small test-only table using the same sampler, pads, and lane
    // geometry as the payments, with just one path at each level.
    let p = PolynomialPolicy {
        data_words: 73,
        layers: [
            Layer {
                positions_log: 8,
                k: 112,
                degree: 11,
                queries: 1,
            },
            Layer {
                positions_log: 6,
                k: 7,
                degree: 11,
                queries: 1,
            },
        ],
    };
    let mut t = Blake2sTranscript::with_domain("opening test");
    let w = t.fields(p.data_words);
    let weights = t.fields(w.len());
    let target = crate::binary_field::dot(&w, &weights);
    let (m, seed) = p.prepare_message(&w).unwrap();
    let oracle = commit(p.initial_params(), &m).unwrap();
    let root = oracle.root();
    let (binding, prepared) = p.bind(root, &m, seed).unwrap();
    let claim = |binding| PackedClaim {
        root,
        binding,
        weights: weights.clone(),
        target,
        context: [4; 32],
    };
    let mut bytes = p.prove(claim(&binding), &m, &oracle, &prepared).unwrap();
    assert!(p.verify(claim(&binding), &bytes));
    assert!(!p.verify(claim(&binding), &bytes[1..]));
    let mut false_claim = claim(&binding);
    false_claim.target += F::ONE;
    assert!(!p.verify(false_claim, &bytes));
    let mut edited = Binding {
        mixer_seed: seed,
        values: binding.values.clone(),
    };
    edited.values[0] ^= 1;
    assert!(!p.verify(claim(&edited), &bytes));
    let v0 = 16 + 8 * 32;
    let child_pin = v0 + 64;
    let first_row = child_pin + 11 * 32;
    let second_rounds = first_row + (LANES + 8 + 1) * 32;
    let v1 = second_rounds + 8 * 32;
    let terminal = v1 + 32;
    let last_row = terminal + p.layers[1].k * 32;
    for i in [
        0,
        16,
        v0,
        v0 + 32,
        child_pin,
        first_row,
        second_rounds,
        v1,
        terminal,
        last_row,
        bytes.len() - 1,
    ] {
        bytes[i] ^= 1;
        assert!(!p.verify(claim(&binding), &bytes), "offset {i}");
        bytes[i] ^= 1;
    }
}
