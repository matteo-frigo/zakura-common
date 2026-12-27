//! Experimental polynomial-challenge opening for Ironwood payments.
//! The parameter sets are research profiles, not security certificates.
//! The circuit, BitZ, GKR and trace packing still terminate in PackedClaim.
mod field;
mod mixer;
mod quotient;
mod sampler;

use super::{
    Binding, Blake2sTranscript, Code, F, Hash, NovelBasis, Oracle, PackedClaim, Seed, Transcript,
    Wire, commit, commitment, compact_mask::PAD_WORDS, random_fields, random_seed,
};
use alloc::{vec, vec::Vec};
use field::{E, dot};

const FOLDS: usize = 4;
const LANES: usize = 1 << FOLDS;
const BLOCK: usize = 2 * LANES * LANES;
const OPENING: &str = "Hinoki polynomial opening v2";
const INITIAL: &str = "Hinoki polynomial witness fingerprint v2";

#[derive(Clone, Copy, Debug)]
struct Layer {
    positions_log: usize,
    k: usize,
    degree: usize,
    queries: usize,
}

impl Layer {
    fn code(self) -> Code {
        let log = self.k.next_power_of_two().ilog2() as usize;
        Code {
            message_log: log + FOLDS + 1,
            lanes_log: FOLDS + 1,
            log_inv_rate: self.positions_log - log,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct PolynomialPolicy {
    data_words: usize,
    layers: [Layer; 2],
}

impl PolynomialPolicy {
    pub(crate) fn new(packed_log: usize, data_words: usize, expanded: bool) -> Option<Self> {
        // Only the two measured layouts. Do not extrapolate the query
        // bounds from the rounded length to arbitrary circuit schedules.
        // Both profiles use the same mixer, fold schedule and salts.
        // The expanded layout trades encoding work for fewer sampled rows.
        // The two sampling errors share a single budget (formal/Profiles).
        let (positions, degrees, queries) = match (data_words, expanded) {
            (61_609, false) => ([17, 15], [121, 11], [22, 17]),
            (99_985, false) => ([18, 16], [199, 18], [21, 16]),
            (61_609, true) => ([18, 17], [136, 13], [19, 14]),
            (99_931, true) => ([19, 18], [230, 22], [18, 13]),
            _ => return None,
        };
        let terminal = (data_words + PAD_WORDS).div_ceil(BLOCK);
        let layers = [
            Layer {
                positions_log: positions[0],
                k: terminal * LANES,
                degree: degrees[0],
                queries: queries[0],
            },
            Layer {
                positions_log: positions[1],
                k: terminal,
                degree: degrees[1],
                queries: queries[1],
            },
        ];
        let p = Self { data_words, layers };
        (packed_log <= p.initial_params().message_log && p.views() <= PAD_WORDS).then_some(p)
    }

    pub(in crate::pcs) fn initial_params(&self) -> Code {
        self.layers[0].code()
    }

    pub(in crate::pcs) fn packed_words(&self) -> usize {
        1 << self.initial_params().message_log
    }

    pub(in crate::pcs) fn final_log(&self) -> usize {
        self.layers[1].k.next_power_of_two().ilog2() as usize
    }

    pub(in crate::pcs) fn frame(&self) -> Vec<u8> {
        let mut bytes = OPENING.as_bytes().to_vec();
        bytes.extend_from_slice(
            b"/F128-0x87/beta^2=beta+X^127/lo-hi/two-convolution-X-v1/Q-transform-BM-v1",
        );
        for n in [self.data_words, PAD_WORDS, LANES, self.packed_words()] {
            bytes.extend_from_slice(&(n as u64).to_le_bytes());
        }
        for layer in self.layers {
            for n in [layer.positions_log, layer.k, layer.degree, layer.queries] {
                bytes.extend_from_slice(&(n as u64).to_le_bytes());
            }
        }
        bytes
    }

    pub(in crate::pcs) fn binding_bytes(&self) -> usize {
        self.layers[0].degree * size_of::<E>()
    }

    fn views(&self) -> usize {
        let [a, b] = self.layers;
        // One trace coordinate. Both pins, two coefficients per binary
        // fold, one quotient claim per layer, terminal and opened lanes.
        1 + 2
            * (a.degree
                + b.degree
                + 2 * (2 * FOLDS + 1)
                + b.k
                + a.queries * LANES
                + b.queries * (LANES - 1))
    }

    pub(in crate::pcs) fn accepts_proof_len(&self, len: usize) -> bool {
        // The initial root, seed and first pin are in the header.
        let mut fixed = self.views() * size_of::<F>() - self.binding_bytes() + size_of::<Hash>();
        let (mut min, mut max) = (0, 0);
        for layer in self.layers {
            fixed += layer.queries * size_of::<Seed>();
            let (lo, hi) = commitment::sibling_bounds(layer.queries, layer.code().positions());
            min += lo;
            max += hi;
        }
        len.checked_sub(fixed).is_some_and(|n| {
            n.is_multiple_of(size_of::<Hash>()) && (min..=max).contains(&(n / size_of::<Hash>()))
        })
    }

    pub(in crate::pcs) fn prepare_message(&self, logical: &[F]) -> Option<(Vec<F>, Seed)> {
        (logical.len() == self.data_words).then_some(())?;
        let seed = random_seed()?;
        let message = mixer::mask(
            logical,
            random_fields(PAD_WORDS)?,
            &seed,
            self.packed_words(),
        );
        Some((message, seed))
    }

    fn initial_challenge(&self, root: Hash, seed: Seed) -> Option<Challenge> {
        let mut t = Blake2sTranscript::with_domain(INITIAL);
        t.absorb_slice(&self.frame());
        t.absorb_slice(&root);
        t.absorb_slice(&seed);
        Challenge::sample(&mut t, self.layers[0].degree)
    }

    pub(in crate::pcs) fn bind(
        &self,
        root: Hash,
        message: &[F],
        mixer_seed: Seed,
    ) -> Option<(Binding, Prepared)> {
        let challenge = self.initial_challenge(root, mixer_seed)?;
        let (remainder, quotient) = challenge.divide(message, self.layers[0].k);
        let values = remainder.into_iter().flat_map(E::encode).collect();
        Some((
            Binding { mixer_seed, values },
            Prepared {
                challenge,
                quotient,
            },
        ))
    }
}

pub(in crate::pcs) struct Prepared {
    challenge: Challenge,
    quotient: Vec<E>,
}

struct Challenge {
    g: Vec<E>,
    h: Vec<Vec<E>>,
}

fn sample_fields(t: &mut Blake2sTranscript, count: usize) -> Vec<E> {
    let mut bytes = vec![[0; 32]; count];
    t.fill_sampling_bytes(bytes.as_flattened_mut());
    bytes.into_iter().map(E::decode).collect()
}

fn evaluate(poly: &[E], x: F) -> E {
    poly.iter().rev().fold(E::ZERO, |value, &c| value * x + c)
}

impl Challenge {
    fn sample(t: &mut Blake2sTranscript, d: usize) -> Option<Self> {
        t.absorb_slice(b"polynomial modulus v1");
        let g = sampler::sample(t, d)?;
        t.absorb_slice(b"polynomial multipliers v1");
        let h = sample_fields(t, LANES * d)
            .chunks_exact(d)
            .map(<[E]>::to_vec)
            .collect();
        Some(Self { g, h })
    }

    // At a queried x, g(x)Y(x)+R(x) = sum_i c_i(x) W_i(x).
    fn equation(&self, x: F, remainder: &[E], fold: &Fold) -> Equation {
        let g = evaluate(&self.g, x);
        let r = evaluate(remainder, x);
        let mix = fold.mu * g;
        let c = core::array::from_fn(|i| mix * fold.z[i] + evaluate(&self.h[i], x));
        Equation { g, r, c }
    }
}

struct Equation {
    g: E,
    r: E,
    c: [E; LANES],
}

struct Claim {
    weights: Vec<E>,
    target: E,
}

struct Fold {
    z: [E; LANES],
    mu: E,
    child: Option<Vec<E>>,
}

fn fold(values: &mut Vec<E>, x: E) {
    for i in 0..values.len() / 2 {
        let (lo, hi) = (values[2 * i], values[2 * i + 1]);
        values[i] = lo + x * (lo + hi);
    }
    values.truncate(values.len() / 2);
}

impl Transcript<'_> {
    fn extension(&mut self, count: usize, send: impl FnOnce() -> Vec<E>) -> Option<Vec<E>> {
        let encoded = self.framed_bytes(count, || send().into_iter().map(E::encode).collect())?;
        Some(encoded.into_iter().map(E::decode).collect())
    }

    fn challenge(&mut self) -> E {
        let mut bytes = [0; 32];
        self.challenger.fill_sampling_bytes(&mut bytes);
        E::decode(bytes)
    }

    /// Send the constant and quadratic coefficients. H(0)+H(1)=target
    /// fixes the linear coefficient. Bind low lane bits first.
    fn fold_claim(
        &mut self,
        claim: &mut Claim,
        mut message: Option<Vec<E>>,
        quotient: Option<&[E]>,
    ) -> Option<Fold> {
        let mut z = [E::ZERO; LANES];
        z[0] = E::ONE;
        for round in 0..FOLDS {
            let poly = self.extension(2, || {
                let words = message.as_ref().unwrap();
                let mut constant = E::ZERO;
                let mut quadratic = E::ZERO;
                for (&[a, b], &[u, v]) in words
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .zip(claim.weights.as_chunks::<2>().0)
                {
                    constant += a * u;
                    quadratic += (a + b) * (u + v);
                }
                vec![constant, quadratic]
            })?;
            let x = self.challenge();
            claim.target = poly[0] + x * (claim.target + (x + E::ONE) * poly[1]);
            for i in 0..1 << round {
                let high = z[i] * x;
                z[i] += high;
                z[i + (1 << round)] = high;
            }
            fold(&mut claim.weights, x);
            if let Some(m) = &mut message {
                fold(m, x);
            }
        }
        let v = self.extension(1, || vec![dot(&claim.weights, quotient.unwrap())])?[0];
        let mu = self.challenge();
        claim.target = mu * claim.target + v;
        if let Some(m) = &mut message {
            for (u, &q) in m.iter_mut().zip(quotient?) {
                *u = mu * *u + q;
            }
        }
        Some(Fold {
            z,
            mu,
            child: message,
        })
    }

    /// The terminal polynomial fixes one lane, chosen separately at
    /// each site. Hash the full reconstructed row in both directions.
    fn terminal_row(&mut self, eq: &Equation, y: E, row: Option<&[F]>) -> Option<[E; LANES]> {
        let omit = eq.c.iter().position(|&c| c != E::ZERO)?;
        let sent = self.fixed(LANES - 1, || {
            row.unwrap()
                .as_chunks::<2>()
                .0
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != omit)
                .map(|(_, &p)| E::pair(p).encode())
                .collect()
        })?;
        let mut values = [E::ZERO; LANES];
        let mut fields = sent.into_iter();
        for (i, slot) in values.iter_mut().enumerate() {
            if i != omit {
                *slot = E::decode(fields.next()?);
            }
        }
        values[omit] = (eq.g * y + eq.r + dot(&eq.c, &values)) * eq.c[omit].inverse()?;
        for v in values {
            self.challenger.absorb_slice(&v.encode());
        }
        Some(values)
    }

    fn authenticate(
        &mut self,
        layer: Layer,
        root: Hash,
        oracle: Option<&Oracle>,
        indices: &[usize],
        rows: &[[E; LANES]],
    ) -> Option<()> {
        let positions = layer.code().positions();
        let count = commitment::sibling_count(indices, positions);
        let siblings = self.framed_bytes(count, || oracle.unwrap().open(indices))?;
        let salts = self.framed_bytes(indices.len(), || oracle.unwrap().salts(indices))?;
        let leaves: Vec<_> = rows
            .iter()
            .zip(salts)
            .map(|(row, salt)| {
                commitment::hash_salted_leaf(row.map(E::words).as_flattened(), &salt)
            })
            .collect();
        commitment::verify(root, positions, indices, &leaves, &siblings).then_some(())
    }
}

struct Prover<'a> {
    message: &'a [F],
    oracle: &'a Oracle,
    prepared: &'a Prepared,
}

impl PolynomialPolicy {
    fn run(
        &self,
        t: &mut Transcript<'_>,
        statement: PackedClaim<'_>,
        prover: Option<Prover<'_>>,
    ) -> Option<()> {
        let [first, second] = self.layers;
        let PackedClaim {
            root,
            binding,
            context,
            weights,
            target,
        } = statement;
        (binding.values.len() == self.binding_bytes()).then_some(())?;
        let (logical, tail) = weights.split_at_checked(self.data_words)?;
        if tail.iter().any(|&x| x != F::ZERO) {
            return None;
        }
        let challenge;
        let initial = match &prover {
            Some(p) => &p.prepared.challenge,
            None => {
                challenge = self.initial_challenge(root, binding.mixer_seed)?;
                &challenge
            }
        };
        let remainder: Vec<_> = binding
            .values
            .as_chunks()
            .0
            .iter()
            .copied()
            .map(E::decode)
            .collect();
        t.challenger.absorb_slice(&self.frame());
        t.challenger.absorb_slice(&root);
        binding.absorb(&mut t.challenger);
        t.challenger.absorb_slice(&context);
        t.challenger.absorb_fields(logical);
        t.challenger.absorb_slice(&target.to_bytes());
        let len = first.k * LANES;
        let extended = mixer::extend(logical, &binding.mixer_seed, 2 * len);
        let weights: Vec<_> = extended
            .as_chunks()
            .0
            .iter()
            .copied()
            .map(E::weight)
            .collect();
        let message: Option<Vec<_>> = prover.as_ref().map(|p| {
            p.message[..2 * len]
                .as_chunks()
                .0
                .iter()
                .copied()
                .map(E::pair)
                .collect()
        });
        let inner = message.as_ref().map(|m| dot(&weights, m));
        if inner.is_some_and(|v| v.trace() != target) {
            return None;
        }
        let lift = t.fields(1, || vec![inner.unwrap().0])?[0];
        let mut claim = Claim {
            weights,
            target: E(lift, target),
        };
        let mut first_fold = t.fold_claim(
            &mut claim,
            message,
            prover.as_ref().map(|p| p.prepared.quotient.as_slice()),
        )?;

        // Commit and pin the child before drawing any parent sites.
        let child_words = first_fold.child.as_ref().map(|child| {
            let mut words: Vec<_> = child.iter().flat_map(|v| v.words()).collect();
            words.resize(1 << second.code().message_log, F::ZERO);
            words
        });
        let child_oracle = match &child_words {
            Some(words) => Some(commit(second.code(), words)?),
            None => None,
        };
        let child_root = t.framed_bytes(1, || vec![child_oracle.as_ref().unwrap().root()])?[0];
        let next = Challenge::sample(&mut t.challenger, second.degree)?;
        let mut quotient = None;
        let next_remainder = t.extension(second.degree, || {
            let (pin, q) = next.divide(child_words.as_ref().unwrap(), second.k);
            quotient = Some(q);
            pin
        })?;

        let indices = t.positions(first.queries, first.code().positions());
        let oracle = prover.as_ref().map(|p| p.oracle);
        let opened = t.fields(indices.len() * 2 * LANES, || oracle.unwrap().rows(&indices))?;
        let rows: Vec<_> = opened
            .as_chunks::<2>()
            .0
            .as_chunks::<LANES>()
            .0
            .iter()
            .map(|row| row.map(E::pair))
            .collect();
        t.authenticate(first, root, oracle, &indices, &rows)?;

        // Batch the implied child evaluations with its current claim.
        let log = first.k.next_power_of_two().ilog2() as usize;
        let basis = NovelBasis::new(log);
        for (&index, row) in indices.iter().zip(rows) {
            let x = F::from_bits(index as u128);
            let eq = initial.equation(x, &remainder, &first_fold);
            let gamma = t.challenge();
            claim.target += gamma * (dot(&eq.c, &row) + eq.r) * eq.g.inverse()?;
            for (w, b) in claim.weights.iter_mut().zip(basis.at(log, x)) {
                *w += gamma * b;
            }
        }
        let mut last = t.fold_claim(&mut claim, first_fold.child.take(), quotient.as_deref())?;
        let terminal = t.extension(second.k, || last.child.take().unwrap())?;
        (dot(&terminal, &claim.weights) == claim.target).then_some(())?;

        let indices = t.positions(second.queries, second.code().positions());
        let opened = child_oracle.as_ref().map(|o| o.rows(&indices));
        let mut rows = Vec::with_capacity(indices.len());
        for (j, &index) in indices.iter().enumerate() {
            let x = F::from_bits(index as u128);
            let eq = next.equation(x, &next_remainder, &last);
            let y = terminal
                .iter()
                .zip(basis.at(self.final_log(), x))
                .fold(E::ZERO, |s, (&v, b)| s + v * b);
            let row = opened
                .as_ref()
                .map(|all| &all[2 * LANES * j..2 * LANES * (j + 1)]);
            rows.push(t.terminal_row(&eq, y, row)?);
        }
        t.authenticate(second, child_root, child_oracle.as_ref(), &indices, &rows)
    }

    pub(in crate::pcs) fn prove(
        &self,
        claim: PackedClaim<'_>,
        message: &[F],
        oracle: &Oracle,
        prepared: &Prepared,
    ) -> Option<Vec<u8>> {
        let mut t = Transcript::with_domain(Wire::Prove(Vec::new()), OPENING);
        self.run(
            &mut t,
            claim,
            Some(Prover {
                message,
                oracle,
                prepared,
            }),
        )?;
        let Wire::Prove(proof) = t.wire else {
            unreachable!()
        };
        self.accepts_proof_len(proof.len()).then_some(proof)
    }

    pub(in crate::pcs) fn verify(&self, claim: PackedClaim<'_>, proof: &[u8]) -> bool {
        let mut t = Transcript::with_domain(Wire::Verify(proof), OPENING);
        self.accepts_proof_len(proof.len())
            && self.run(&mut t, claim, None).is_some()
            && matches!(t.wire, Wire::Verify([]))
    }
}

#[cfg(test)]
mod tests;
