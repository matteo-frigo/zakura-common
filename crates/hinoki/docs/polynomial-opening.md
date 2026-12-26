# Experimental polynomial opening for Ironwood payments

Select `JoinSplitKey::<2>::experimental_polynomial()` or the same constructor
with `5`. The default constructor still selects scalar BEEP. Each choice
checks its own pinned key digest. Only the two payment profiles are supported.
The serialized device key remains scalar-only. No claim about production
security follows from the proof-size measurements or the tests.

[Measurements, straight Polygero estimates and reproduction instructions](polynomial-benchmarks.md)

## What the four folds do

At each layer, write the coefficient vector as 16 lanes of length k. The
claim is the sum over the four Boolean lane bits of the inner products of
the message and weight vectors. Multilinearly extend both vectors. Their
product has individual degree two, so eliminating the lane bits takes
four quadratic sumcheck rounds. Each sends the constant and quadratic
coefficients. The old target fixes the linear coefficient. This costs
eight extension elements (256 bytes) per layer.

The resulting claim still involves one length-k polynomial U. The prover
sends the value of the same folded functional on the quotient Z, then
receives a new scalar μ. Only Y = μU + Z has to be passed to the child.
This is why the entire child fits in k elements. A random combination of
the lanes alone would check proximity but would not establish the original
weighted sum with different weights on every lane.

Full recursive Polygero can avoid the binary sumcheck. Its two responses
carry both a proximity polynomial and a polynomial for the linear constraint.
The latter has room for 2k coefficients. In the paper's notation the child
packs 3k+s coefficients before any split into early and late messages.
A fair fold-free comparison needs a new child layout, masking analysis
and parameter selection. The 512 bytes spent on the two sumchecks are
not a prediction of the savings from such a change.

## What the implementation binds

The existing circuit, BitZ, GKR, and dual trace packing are unchanged.
The mask puts 2,048 fresh base-field pads r before w+Cr, with
C[i,j] = a[i+j] + X^i b[i+j]. Two labeled BLAKE2Xs streams supply a and b.
The weights are (Cᵀℓ, ℓ). Padding to complete 512-word blocks is zero.
The internal Cantor transform computes these same Hankel products. It does
not change the existing commitment basis or the meaning of the XOF outputs.

Adjacent words represent x+βy, with β²=β+X^127. The weight for (u,v) is
(u+v)+βu, so the relative trace of the product is ux+vy. The prover supplies
only the missing low coordinate of the lifted target. The 32 base-field
words in each salted leaf represent 16 extension lanes.

The first root and mixer seed determine the initial polynomial challenges.
The complete remainder is absorbed before circuit challenges. The next
root and its remainder precede the first queries. After authenticating
the first rows the verifier batches their implied evaluations into the
child claim. The terminal polynomial precedes the second queries. The
first nonzero coefficient at each site determines the lane reconstructed
before hashing. The opening has no work nonces. Earlier work checks remain.

The modulus sampler uses a fixed auxiliary field for each degree. It draws
an element, computes its minimal polynomial by power projection and
Berlekamp–Massey, and rejects proper-subfield draws. Every degree-d monic
irreducible has d roots, giving the same conditional probability for each
polynomial under uniform input. Two failed draws abort. The sampler tests
check the auxiliary constants and evaluate each sampled modulus at its
generator using independent schoolbook multiplication. Lane products use
the normalized additive FFT and monic division. The prover caches the
first quotient. The verifier uses only the public polynomials at queried sites.

## Proof reuse and remaining work

This is a paper argument for reuse, with fixed authenticated tables and
independent public coins. It is not a security certificate for the Rust
Fiat–Shamir transcript. The [Lean development](../formal/README.md) proves a conditional
reduction for the public-coin opening.

The backward induction is related to the recursive extraction argument
in `longfellow-zk/formal/polygero/README.md` at `7b921f84`. The distinction
between early selection and later extraction also appears in
`longfellow-zk/formal/witness-selection/README.md`.

### Matching the response fingerprint

Write g for the fresh irreducible of degree d, hᵢ for the independent
polynomials of degree below d, zᵢ for the multilinear lane weights at the
four sumcheck coins, and R for the early remainder. The row equation takes
the following form.

    Bᵢ = hᵢ + g μ zᵢ
    P  = R + g Y
    P(x) = Σᵢ Bᵢ(x) Wᵢ(x) on the agreement set.

The leading scalars have the structured form μzᵢ. The uniform full-vector
and scalar-check bounds
therefore need adjustments. The following are the proposed adjustments.

1. **Rank.** Use the span of polynomials of degree below k+d together
   with the shifts XʲWᵢ for 0 ≤ j < d. For a fixed g and fixed values of
   all five late coins, the high-degree terms are a fixed translation.
   The independence of all coefficients of hᵢ gives the usual rank cost
   on any fixed independent subset, even for an affine right-hand side.
   Apply basis counting to the truncated span. A union over
   the five coins permits adaptive intervening messages. Do not use
   uniformity of a full vector of degree-d challenges.

2. **Common multiplier.** Suppose the span on a large agreement set has
   dimension k+d+p with p < d. Select a basis of sites and one extra site.
   Barycentric duality gives a multiplier D of degree
   at most p, nonzero at the extra site. There are d shifts here, so the
   numerator bound becomes **degree at most k+p**, one higher than in
   the argument that includes the last shift. Cross products of two local
   explanations have degree at most k+2p, strictly below k+d+p.
   Equality on the basis therefore extends the same explanation to all
   sites, even at the boundary p=d−1. The original, uncancelled
   multiplier accounts for possible disagreement sites.

3. **Early selection.** Multiply the row equation by D. With at least
   k+d+p+1 agreement sites it is a polynomial identity. Reducing modulo
   g gives the response fingerprint because D is invertible
   modulo g. The collision argument applies to distinct rational tuples,
   with the changed cross-product degree bound above.
   Fix the table and consider all classes supported on at least A sites.
   This list exists before the challenges. Charge the event that *any
   pair* has colliding fingerprints. Outside it, the remainder selects
   at most one class. A later large agreement set outside the rank
   exception must explain that same class. This implication is
   retrospective. The scalar check uses fresh coins without conditioning
   on later success or on avoiding the rank exception.

4. **Structured scalar check.** For a selected explanation with
   numerators Nᵢ, put U₀ = (Σ hᵢNᵢ − DR)/g. Work modulo the linear
   subspace D times the polynomials of degree below k. If some Nᵢ has
   nonzero class, choose a linear functional on the quotient detecting
   it. Applied to U₀ + μ Σ zᵢNᵢ, this gives a nonzero polynomial in the
   five fresh coins. The coefficient of μ is nonzero because evaluating
   the four lane coins at the corresponding Boolean vertex isolates
   that Nᵢ. Its total degree including μ is at most five. This gives
   a Schwartz–Zippel argument in place of the independent-scalar lemma.
   It covers both a residual denominator and an excessive numerator degree.

5. **Extraction and recursion.** For a factoring explanation, scan the
   full table against P and B. At most p sites of the agreement set can
   be wrong. Its size exceeds k+2p, so unique punctured decoding
   suffices. Check a common error set and the polynomial identity.
   Start with the terminal polynomial and work backwards. The tuple
   recovered from the second table must be the one selected by its
   early remainder, which preceded the first query. It then specifies
   the first Y. This is the step that allows parent sampling against a
   fixed child. One must also charge the batch of parent evaluations,
   the sumcheck transitions, and mixing the quotient claim after v.

There is no transfer of the existing numerical certificates. The adaptive
event accounting, concrete parameter inequalities and witness relation
must be checked together. A full implementation argument also has to
relate the authenticated tables to the salted trees, justify transcript
sampling and its aborts, and connect the extracted packed claim to the
circuit. Longfellow's transcript and masks differ. Its zero-knowledge
result does not establish joint hiding for this seeded two-convolution
mixer. In particular, treating an expanded public seed as independent
uniform coefficients requires a separate random-oracle argument.

## Numerical check on the proposal

The [calculator](polynomial_sizes.py) evaluates equations (2), (5), (6)
and (7) in the shared proposal with rational arithmetic. It retains the
conservative factor |E|⁵ in the rank term. Entries in the last three
columns are negative base-two logarithms of the proposed bounds.

| Layer | k | d | A | Rank threshold | Shortening | Rank | Collision | Sampling |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2×2 first | 2,016 | 110 | 2,618 | 63 | 2,139 | 211.246 | 205.561 | 130.002 |
| 2×2 second | 126 | 11 | 172 | 11 | 146 | 243.019 | 299.817 | 130.077 |
| 5×5 first | 3,216 | 200 | 3,600 | 110 | 3,434 | 257.502 | 313.927 | 130.002 |
| 5×5 second | 201 | 18 | 243 | 15 | 229 | 358.257 | 336.134 | 130.027 |

For the last row the chat lists rank threshold 18. That makes the
denominator in (5) negative at shortening 229. Threshold 15 reproduces
both quoted bounds, with overlap 229. The fingerprint degree stays 18.
Only the analysis uses the threshold. The two-layer subtotals for these
three terms are 129.039 and 129.014 bits. These calculations do not
certify the hypotheses of the bounds or the composed protocol.

## Lean coverage

The [formal development](../formal/README.md) proves a conditional
two-layer soundness bound starting from the packed extension-field
claim. It includes the tensor-product scalar test, sampling without
replacement, the honest strategy on ideal tables, and the algebra
of row reconstruction. The rank and early fingerprint arguments
still need to establish the remaining probability hypothesis.

[Hinoki's opening draft](https://github.com/zcash/pqzcash/pull/97)
covers a different aspect of verification. To match its Rust replay
coverage we still need the extension encoding, challenge streams,
modulus sampler, authentication paths and refusal behavior. The trace
and mixer must also be connected to the initial packed statement.
The [zero-knowledge draft](https://github.com/zcash/pqzcash/pull/100)
uses structured seedless placement. Its guarantees do not transfer
directly to the seeded mixer.
