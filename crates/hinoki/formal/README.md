# A conditional proof for Hinoki's polynomial opening

The opening starts from a base-field inner product and checks a paired
claim over an extension field of size q. The model uses independent
public coins with no grinding in the opening.
The verifier sends two groups of four sumcheck challenges, one mixing
coin per group, a single vector of batch coefficients and two sets of
distinct sampled sites. All probabilities are ratios of finite counts.

## Running the checks

Run `./crates/hinoki/formal/check.sh` from the repository root. It uses
Lean 4.31.0 and a built Longfellow mathlib environment. The default
expects a sibling checkout named `longfellow-zk`. Alternatively set
`LONGFELLOW_FORMAL` to the absolute path of its `formal` directory.
The tested Longfellow revision was `7b921f8462435070e10fc94d488d9547b8385acb`
with mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

The script rebuilds Longfellow's `SumcheckV1.Counting` and the opening
modules in a fresh temporary directory. [Audit.lean](Audit.lean)
checks 34 results for unexpected transitive axioms. The allowlist is
`propext`, `Classical.choice` and `Quot.sound`. The arithmetic checks
use kernel evaluation. There is no dependency on native proof evaluation.

## Reading the results

* [Opening](HinokiOpening/Opening.lean) proves `Game.acceptance_cover`
  and `opening_soundness`. An invalid initial statement means an absent
  selected message or a false inner product on that message. Acceptance
  of such a statement has probability at most ε₀ + ε₁ + 19/q, assuming
  the two sampled consistency tests fail with probabilities at most ε₀
  and ε₁. Each failure means all sampled rows agree but the selection
  is absent or the output is wrong. The first output is the selected
  child, the second is the transmitted terminal vector.
* [Folds](HinokiOpening/Folds.lean) types each reply before its coin.
  The next reply can depend on that coin. A false claim can become true
  at at most two roots per round and one coin per quotient combination.
  [Batch](HinokiOpening/Batch.lean) charges 1/q for the whole batch by
  translating one coordinate. This gives (8 × 2 + 2 + 1)/q.
* [Protocol](HinokiOpening/Protocol.lean) fixes both tables and outputs
  before their respective sample sets. The child response can depend
  on the first sample and batch. [Sampling](HinokiOpening/Sampling.lean)
  bounds a pass below agreement threshold A by the ratio
  τ = C(A−1,t)/C(n,t) for t distinct uniform sites out of n.
* [Tensor](HinokiOpening/Tensor.lean) proves a 5/q bound on the structured
  scalar test for any fixed candidate with an improper lane.
  [Explanation](HinokiOpening/Explanation.lean) models multiplication
  by a common denominator as an injective linear map. Its range encodes
  the allowed quotient degree. The four fold coins are shared with
  sumcheck. A union bound needs no independence between the two tests.
* [Reduction](HinokiOpening/Reduction.lean) proves the bound
  δ₀ + δ₁ + τ₀ + τ₁ + 29/q. The extra 10/q covers the two tensor tests.
  The residual event δ at a layer requires at least A agreeing sites
  with either a failure to match the early selection when the candidate
  factors or a failure of the cleared polynomial identity. Candidate
  functions are fixed before their layer's five coins, and the child
  candidate is fixed before the first query. A candidate cannot be
  picked retrospectively from an accepting transcript.
* [Packing](HinokiOpening/Packing.lean) proves `mask_dot` for any matrix
  and a zero suffix. It proves `packed_claim_iff` for a field embedding
  with β² = β + A and unique high coordinates. The transmitted low word
  may be dishonest. `logical_bound` lifts a packed bound to the logical
  weights and data, assuming that a present root selection is their
  indicated encoding. The matrix can depend on the outer randomness.
* [Estimates](HinokiOpening/Estimates.lean) writes the proposed rank and
  fingerprint estimates as integer ratios, cancelling common factorials.
  [Profiles](HinokiOpening/Profiles.lean) checks every estimate against
  2⁻¹⁴², both distinct-query budgets, the 3,072-word limit, the rounded
  dimensions and the fixed opening bytes. The check uses exact integers.
* `payment2`, `payment5`, `paymentExpanded2` and `paymentExpanded5` bound the
  public-coin failure probability by 2⁻¹²⁹ for q = 2²⁵⁶ **assuming**
  δ₀ + δ₁ ≤ 2⁻¹⁴⁰. Alternatively, `Layout.of_estimates` takes two explicit
  hypotheses that each residual probability is at most the corresponding
  sum of rank and fingerprint estimates. For example, use
  `expanded5.of_estimates certExpanded5.1` with that layout's hypotheses.

| Payment and tables | Terminal width | Sites | Queries | Agreement cutoffs | Sampling bounds × 2¹⁴⁰ | Fixed opening bytes |
|---|---:|---|---|---|---|---:|
| 2×2 equal | 127 | 131072 / 32768 | 22 / 17 | 2255 / 153 | 1906 / 118 | 29648 |
| 5×5 equal | 202 | 262144 / 65536 | 21 / 16 | 3649 / 235 | 1360 / 577 | 33712 |
| 2×2 expanded | 127 | 262144 / 131072 | 19 / 14 | 2360 / 171 | 1748 / 31 | 27024 |
| 5×5 expanded | 202 | 524288 / 262144 | 18 / 13 | 3620 / 241 | 1692 / 318 | 31664 |

The two sampling bounds may be unequal. Their sum must be at most
2046 units of 2⁻¹⁴⁰. One further unit covers the residual hypothesis
and the last covers 29/q. The byte calculation models the wire fields.
It excludes the variable authentication paths and the circuit reductions.

[Completeness](HinokiOpening/Completeness.lean) constructs an honest
strategy accepted for every tape when the initial claim holds and the
tables supply genuine evaluations. [Rows](HinokiOpening/Rows.lean)
proves the tensor expansion, the equation giving each implied evaluation
assuming the quotient identity and nonzero modulus at the site, and
reconstruction of a lane with nonzero coefficient. This does not bound
the probability that no such lane exists.

## Boundary

The model assumes the two probability bounds on unsupported high
agreement. Proving them would require constructing the early candidates
and establishing the rank, common multiplier and fingerprint arguments
for this protocol. The kernel checks the numerical consequences of these
estimates. It does not prove the estimates apply to the committed tables.

The field representation, FFT mixer implementation, mapping of packed
positions, transcript sampling, Merkle binding, and correspondence to
Rust still require verification. The matrix identity proves correctness
for honest masking. It gives no hiding guarantee. Fiat–Shamir security
and zero knowledge remain open.
