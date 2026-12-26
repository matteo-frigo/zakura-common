import HinokiOpening.Probability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! The packed claim, quadratic round and affine combination. -/

set_option autoImplicit false
noncomputable section
open Classical Finset Polynomial
namespace HinokiOpening

variable {F I : Type} [Field F] [Fintype I]

/-- A length-indexed packed vector, including all lanes. -/
abbrev Vec (F I : Type) := I → F

def dot (w m : Vec F I) : F := ∑ i, w i * m i

/-- A verifier claim. The message is a separate input for analysis. -/
structure Claim (F I : Type) where
  w : Vec F I
  t : F

def Claim.Holds (c : Claim F I) (m : Vec F I) : Prop := c.t = dot c.w m

/-- The two transmitted coefficients, in constant, quadratic order. -/
abbrev Reply (F : Type) := F × F

/-- The linear coefficient follows from H(0)+H(1) = t. -/
def update (t : F) (p : Reply F) (r : F) : F :=
  p.1 + r * (t - p.1 - p.1 + (r - 1) * p.2)

lemma endpoints (t : F) (p : Reply F) : update t p 0 + update t p 1 = t := by
  unfold update
  ring

/-- Agreement with the Rust formula in characteristic two. -/
lemma update_binary [CharP F 2] (t : F) (p : Reply F) (r : F) :
    update t p r = p.1 + r * (t + (r + 1) * p.2) := by
  have h : (2 : F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
  unfold update
  linear_combination (-r * (p.1 + p.2)) * h

/-- Bind one Boolean lane coordinate by affine interpolation. -/
def bind (v : Vec F (Bool × I)) (r : F) : Vec F I :=
  fun i => v (false,i) + r * (v (true,i) - v (false,i))

def honest (w m : Vec F (Bool × I)) : Reply F :=
  (∑ i, w (false,i) * m (false,i),
   ∑ i, (w (true,i) - w (false,i)) * (m (true,i) - m (false,i)))

lemma honest_eval (w m : Vec F (Bool × I)) (r : F) :
    update (dot w m) (honest w m) r = dot (bind w r) (bind m r) := by
  unfold update dot honest bind
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Query-independent polynomials for the quadratic root count. -/
def roundPoly (t : F) (p : Reply F) : F[X] :=
  C p.1 + X * (C (t - p.1 - p.1) + (X - 1) * C p.2)

lemma eval_roundPoly (t : F) (p : Reply F) (r : F) :
    (roundPoly t p).eval r = update t p r := by
  simp [roundPoly, update]

variable [Fintype F]

/-- Disagreement at the incoming sum forces a nonzero quadratic difference. -/
lemma round_error {t u : F} (h : t ≠ u) (p a : Reply F) :
    pr (fun r => update t p r = update u a r) ≤ 2 / (Fintype.card F : ℚ) := by
  let P := roundPoly t p - roundPoly u a
  have hp : P ≠ 0 := by
    intro hz
    have he : ∀ r, update t p r = update u a r := fun r => by
      rw [← eval_roundPoly, ← eval_roundPoly, sub_eq_zero.mp hz]
    apply h
    calc
      _ = update t p 0 + update t p 1 := (endpoints t p).symm
      _ = _ := by rw [he, he, endpoints]
  have deg : P.natDegree ≤ 2 := by
    unfold P roundPoly
    compute_degree
  suffices H : (univ.filter (fun r => update t p r = update u a r)).card ≤ 2 by
    simpa using pr_count H
  refine le_trans (card_le_degree_of_subset_roots (p := P) ?_) deg
  intro r hr
  have he := (mem_filter.mp (show r ∈ univ.filter
    (fun r => update t p r = update u a r) from hr)).2
  rw [mem_roots hp, IsRoot.def]
  simp [P, eval_roundPoly, he]

/-- An affine identity with distinct slopes has at most one good coin. -/
lemma affine_error {s t : F} (h : s ≠ t) (a b : F) :
    pr (fun r => r * s + a = r * t + b) ≤ 1 / (Fintype.card F : ℚ) := by
  suffices H : (univ.filter (fun r : F => r * s + a = r * t + b)).card ≤ 1 by
    simpa using pr_count H
  apply card_le_one.mpr
  intro x hx y hy
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hy).2
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  linear_combination h₁ - h₂

end HinokiOpening
