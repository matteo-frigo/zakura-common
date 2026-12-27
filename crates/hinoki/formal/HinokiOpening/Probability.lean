import SumcheckV1.Counting
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact rational probabilities over uniform finite coins. -/

set_option autoImplicit false
open Finset Classical
noncomputable section
namespace HinokiOpening

variable {A B : Type} [Fintype A] [Fintype B]

/-- Uniform probability, as a ratio of counts. -/
def pr (p : A → Prop) : ℚ :=
  ((univ.filter p).card : ℚ) / Fintype.card A

lemma pr_mono {p q : A → Prop} (h : ∀ a, p a → q a) : pr p ≤ pr q := by
  unfold pr
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr <|
    card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩)) (by positivity)

lemma pr_equiv (e : A ≃ B) (p : B → Prop) : pr (fun a => p (e a)) = pr p := by
  unfold pr
  congr 2
  · apply card_bij (fun a _ => e a)
    · intro a ha
      simpa using ha
    · exact fun _ _ _ _ h => e.injective h
    · intro b hb
      exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩
  · exact Fintype.card_congr e

lemma pr_one (p : A → Prop) : pr p ≤ 1 := by
  by_cases h : Nonempty A
  · unfold pr
    have hA : 0 < (Fintype.card A : ℚ) := by positivity
    rw [div_le_iff₀ hA, one_mul]
    exact_mod_cast (card_filter_le univ p)
  · haveI : IsEmpty A := not_nonempty_iff.mp h
    simp [pr]

lemma pr_union (p q : A → Prop) : pr (fun a => p a ∨ q a) ≤ pr p + pr q := by
  unfold pr
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le (univ.filter p) (univ.filter q))
  intro a ha
  simpa using ha


lemma pr_count {p : A → Prop} {n : ℕ} (h : (univ.filter p).card ≤ n) :
    pr p ≤ (n : ℚ) / Fintype.card A :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

/-- Count by the entire prefix, without conditioning on acceptance. -/
lemma pr_prod (p : A × B → Prop) :
    pr p = (∑ a, pr (fun b => p (a,b))) / Fintype.card A := by
  unfold pr
  rw [SumcheckV1.card_prod_filter (fun a b => p (a,b)), Fintype.card_prod,
      Nat.cast_mul, Nat.cast_sum]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv]
  ring

variable [Nonempty A]

omit [Nonempty A] in
lemma pr_prod_fst [Nonempty B] (p : A → Prop) : pr (fun z : A × B => p z.1) = pr p := by
  rw [pr_prod]
  have hB : (Fintype.card B : ℚ) ≠ 0 := by positivity
  have aux : ∀ a : A, pr (fun _ : B => p a) = if p a then 1 else 0 := by
    intro a
    by_cases h : p a <;> simp [h, pr, hB]
  simp only [aux, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- Bound a continuation for each good prefix. The suffix can be adaptive. -/
lemma pr_step (p : A × B → Prop) (bad : A → Prop) {e : ℚ} (he : 0 ≤ e)
    (h : ∀ a, ¬bad a → pr (fun b => p (a,b)) ≤ e) :
    pr p ≤ pr bad + e := by
  rw [pr_prod]
  calc
    _ ≤ (∑ a, ((if bad a then (1:ℚ) else 0) + e)) / Fintype.card A := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro a _
      by_cases ha : bad a
      · rw [if_pos ha]
        exact (pr_one _).trans (le_add_of_nonneg_right he)
      · simpa [ha] using h a ha
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
          nsmul_eq_mul, nsmul_eq_mul, mul_one, add_div]
      unfold pr
      have hA : (Fintype.card A : ℚ) ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ _ hA]

lemma pr_each (p : A × B → Prop) {e : ℚ} (he : 0 ≤ e)
    (h : ∀ a, pr (fun b => p (a,b)) ≤ e) : pr p ≤ e := by
  simpa [pr] using pr_step p (fun _ => False) he (fun a _ => h a)

omit [Nonempty A] in
lemma pr_none {p : A → Prop} (h : ∀ a, ¬p a) : pr p = 0 := by
  simp [pr, h]

end HinokiOpening
