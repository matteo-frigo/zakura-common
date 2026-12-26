# A conditional proof for Hinoki's polynomial opening

The model begins at the packed inner product over a finite extension
field of size q. It uses independent public coins, with no grinding.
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
checks 20 results for unexpected transitive axioms. The allowlist is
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
* [Profiles](HinokiOpening/Profiles.lean) proves `payment2` and `payment5`
  for q = 2²⁵⁶. If δ₀ + δ₁ ≤ 2⁻¹⁴⁰, the opening failure probability
  is at most 2⁻¹²⁹. The hypothesis is an explicit sufficient budget.
  Lean checks the sampling inequalities using falling factorials.

| Payment | Terminal width | Sites n | Queries t | Cutoffs A | Upper bounds on τ in units of 2⁻¹⁴⁰ |
|---|---:|---|---|---|---|
| 2×2 | 126 | 131072 / 32768 | 23 / 17 | 2618 / 172 | 1023 / 971 |
| 5×5 | 201 | 262144 / 65536 | 21 / 16 | 3600 / 243 | 1023 / 1006 |

[Completeness](HinokiOpening/Completeness.lean) constructs an honest
strategy accepted for every tape when the initial claim holds and the
tables supply genuine evaluations. [Rows](HinokiOpening/Rows.lean)
proves the tensor expansion, the equation giving each implied evaluation
assuming the quotient identity and nonzero modulus at the site, and
reconstruction of a lane with nonzero coefficient. This does not bound
the probability that no such lane exists.

## Boundary

The model does not construct the early candidates from a committed
table or prove the residual budget. Those steps require rank, common
multiplier and fingerprint estimates. In particular, the calculator's
numerical estimates do not discharge a Lean hypothesis. A concrete
implementation proof also needs transcript sampling, Merkle binding,
the packed trace and mask reduction, and correspondence to Rust. No
Fiat–Shamir or zero-knowledge theorem for this backend is claimed.
