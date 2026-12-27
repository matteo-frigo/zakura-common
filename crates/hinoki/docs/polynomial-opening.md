# Experimental polynomial opening for Ironwood payments

The default `BonsaiJoinSplitKey::new()` uses upstream scalar BEEP.
Two experimental constructors support 2×2 and 5×5 payments. Each prover
and verifier needs the same layout and the corresponding pinned key.
The device key remains scalar-only.

* `BonsaiJoinSplitKey::<2>::experimental_polynomial()` keeps the same
  encoded field payload as BEEP. Use `::<5>` for the larger payment.
* `experimental_polynomial_expanded()` uses more evaluation sites to send
  fewer rows. It also uses a taller BitZ witness grid for 5×5.

[Benchmarks and reproduction instructions](polynomial-benchmarks.md)
cover both variants. The [Lean results](../formal/README.md) are conditional.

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

The circuit constraints, BitZ and GKR algorithms, and dual trace packing
are unchanged. The expanded five-note key raises the grid row log from
16 to 17. The mask puts 3,072 fresh base-field pads r before w+Cr, with
C[i,j] = a[i+j] + X^i b[i+j]. Two labeled BLAKE2Xs streams supply a and b.
The weights are (Cᵀℓ, ℓ). Padding to complete 512-word blocks is zero.
The internal Cantor transform works in blocks of 4,096, padding only
the FFT inputs to a power of two. Independent blocks run in parallel.
The transpose discards the extra coordinates before appending the
original weights. The commitment uses the existing novel basis.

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
before hashing. The polynomial opening uses no grinding. Earlier grinding is unchanged.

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

The conditional public-coin proof checks the event accounting for the
two samples and the inequalities below. The witness selection argument
still has to justify the two remaining hypotheses. A full implementation argument also has to
relate the authenticated tables to the salted trees, justify transcript
sampling and its aborts, and connect the extracted packed claim to the
circuit. Longfellow's transcript and masks differ. Its zero-knowledge
result does not establish joint hiding for this seeded two-convolution
mixer. In particular, treating an expanded public seed as independent
uniform coefficients requires a separate random-oracle argument.

## Numerical checks

Let n be the number of sites, A the threshold for large agreement, k
the occupied dimension, and d the fingerprint degree. Write r for the
rank threshold, s for shortening, t for the number of queries, q = 2²⁵⁶,
B = k + d and H = k + 2r − 2. The [calculator](polynomial_sizes.py)
uses these formulas, with C denoting binomial coefficients.

    rank      = C(n,B) C(n−B,r) / (C(A,B) q^(r−5))
    gap       = (A−s)² − (n−s)(H−s)
    list      = C(n,s) / C(A,s) × floor((n−s)(A−H) / gap)
    collision = list² (1+2H) / q^d
    sampling  = C(A−1,t) / C(n,t)

The first term includes a factor of q⁵ for the five adaptive coins.
The last three columns below are negative base-two logarithms.

| Layout | Layer | n | t | k | d | A | r | s | Rank | Collision | Sampling |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2×2 equal | 1 | 131072 | 22 | 2032 | 121 | 2255 | 69 | 2168 | 297.407 | 147.439 | 129.104 |
| | 2 | 32768 | 17 | 127 | 11 | 153 | 11 | 147 | 181.090 | 144.148 | 133.119 |
| 5×5 equal | 1 | 262144 | 21 | 3232 | 199 | 3649 | 110 | 3450 | 306.960 | 145.876 | 129.591 |
| | 2 | 65536 | 16 | 202 | 18 | 235 | 15 | 230 | 317.819 | 233.578 | 130.828 |
| 2×2 expanded | 1 | 262144 | 19 | 2032 | 136 | 2360 | 77 | 2184 | 272.340 | 147.070 | 129.229 |
| | 2 | 131072 | 14 | 127 | 13 | 171 | 12 | 149 | 151.086 | 142.657 | 135.061 |
| 5×5 expanded | 1 | 524288 | 18 | 3232 | 230 | 3620 | 126 | 3482 | 172.394 | 146.373 | 129.276 |
| | 2 | 262144 | 13 | 202 | 22 | 241 | 17 | 234 | 298.759 | 273.645 | 131.687 |

[Lean](../formal/README.md) proves that all four profiles meet a
conditional 2⁻¹²⁹ opening bound, including 29/q for the algebraic
checks. It proves the sampling contribution and checks the rank and
collision arithmetic. It **assumes** that the two residual probabilities
sum to at most 2⁻¹⁴⁰, or that each is bounded by the proposed rank and
collision expressions. Proving this for the actual committed tables
is the main remaining soundness question.

The formalization also proves the honest matrix and trace identities.
It does not prove that the Rust encoder and verifier implement the model.
Concrete replay coverage would require extension encoding, challenge
streams, modulus sampling, authentication paths and abort behavior.
[Hinoki’s opening draft](https://github.com/zcash/pqzcash/pull/97)
and [zero-knowledge draft](https://github.com/zcash/pqzcash/pull/100)
concern different openings or mask layouts. The two-convolution mixer
still needs a joint hiding argument.
