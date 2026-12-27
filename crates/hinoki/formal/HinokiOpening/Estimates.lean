import HinokiOpening.Reduction

/-! Arithmetic of the proposed high-rank and fingerprint bounds. The
probabilistic link between a residual event and those formulas remains
a hypothesis. The integer comparisons themselves are kernel checked. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
noncomputable section
namespace HinokiOpening

structure Estimate where
  n : ℕ  -- evaluation sites
  k : ℕ  -- occupied dimension
  d : ℕ  -- degree of the irreducible
  a : ℕ  -- agreement threshold
  r : ℕ  -- rank threshold
  s : ℕ  -- shortening

namespace Estimate
variable (x : Estimate)

def b := x.k + x.d
def overlap := x.k + 2 * x.r - 2
def gap := (x.a - x.s)^2 - (x.n - x.s) * (x.overlap - x.s)
def count := (x.n - x.s) * (x.a - x.overlap) / x.gap

-- Cancel b! in choose(n,b)/choose(a,b). Account for the five late coins.
def rankNum := x.n.descFactorial x.b * (x.n - x.b).descFactorial x.r
def rankDen := x.a.descFactorial x.b * x.r.factorial * 2^(256 * (x.r - 5))
-- Cancel s! before squaring the list size bound.
def pinNum := (x.n.descFactorial x.s * x.count)^2 * (1 + 2 * x.overlap)
def pinDen := (x.a.descFactorial x.s)^2 * 2^(256 * x.d)

def cost : ℚ := (x.rankNum : ℚ) / x.rankDen + (x.pinNum : ℚ) / x.pinDen

def Valid : Prop :=
  5 < x.r ∧ x.r ≤ x.d ∧ x.b + x.r ≤ x.a ∧ x.a ≤ x.n ∧
  x.s ≤ x.overlap ∧ x.overlap < x.a ∧ 0 < x.gap ∧
  0 < x.rankDen ∧ 0 < x.pinDen ∧
  x.rankNum * 2^142 ≤ x.rankDen ∧ x.pinNum * 2^142 ≤ x.pinDen

instance : Decidable x.Valid := by unfold Valid; infer_instance

private lemma small (a b : ℕ) (hb : 0 < b) (h : a * 2^142 ≤ b) :
    (a : ℚ) / b ≤ 1 / 2^142 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem bound (h : x.Valid) : x.cost ≤ 1 / 2^141 := by
  obtain ⟨_, _, _, _, _, _, _, hr, hp, h₁, h₂⟩ := h
  refine (add_le_add (small _ _ hr h₁) (small _ _ hp h₂)).trans ?_
  norm_num

end Estimate

end HinokiOpening
