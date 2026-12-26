import HinokiOpening.Algebra

/-! All parent query equations are batched into the child claim with
independent coefficients. The loss is one field inverse per batch. -/

set_option autoImplicit false
noncomputable section
open Classical Finset
namespace HinokiOpening

/-- The authenticated rows imply these linear evaluations of the output.
For an evaluation at x, the weights are the basis values at x. -/
structure Samples (F I J : Type) where
  row : J → Claim F I

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

def Samples.Pass (s : Samples F I J) (y : Vec F I) : Prop :=
  ∀ j, (s.row j).Holds y

def batch (c : Claim F I) (s : Samples F I J) (γ : J → F) : Claim F I where
  w i := c.w i + ∑ j, γ j * (s.row j).w i
  t := c.t + ∑ j, γ j * (s.row j).t

def gap (c : Claim F I) (y : Vec F I) : F := c.t - dot c.w y

lemma gap_zero (c : Claim F I) (y : Vec F I) : gap c y = 0 ↔ c.Holds y :=
  sub_eq_zero

lemma gap_batch (c : Claim F I) (s : Samples F I J) (y : Vec F I) (γ : J → F) :
    gap (batch c s γ) y = gap c y + ∑ j, γ j * gap (s.row j) y := by
  unfold gap batch dot
  simp only [add_mul, sum_mul, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))]
  simp only [mul_sub, sum_sub_distrib, mul_sum, mul_assoc]
  ring

/-- Translation in one coordinate of a random vector, retaining the
translation amount. This is a permutation even on a singleton index set. -/
def slide [DecidableEq J] (j : J) : ((J → F) × F) ≃ ((J → F) × F) where
  toFun z := (fun i => z.1 i + if i = j then z.2 else 0, z.2)
  invFun z := (fun i => z.1 i - if i = j then z.2 else 0, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

variable [Fintype F] [DecidableEq J]

/-- A single nonzero residual suffices for the whole vector. -/
lemma vector_error (d : F) (e : J → F) (j : J) (hj : e j ≠ 0) :
    pr (fun γ : J → F => d + ∑ i, γ i * e i = 0) ≤ 1 / (Fintype.card F : ℚ) := by
  rw [← pr_prod_fst (B := F), ← pr_equiv (slide j)]
  apply pr_each _ (by positivity)
  intro γ
  refine le_trans (pr_mono ?_) (affine_error hj (d + ∑ i, γ i * e i) 0)
  intro r hr
  change d + ∑ i, (γ i + if i = j then r else 0) * e i = 0 at hr
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    if_true] at hr
  linear_combination hr

/-- The previously selected y and all the row messages are parameters
of this theorem, independent of the batch coins. -/
theorem batch_error (c : Claim F I) (s : Samples F I J) (y : Vec F I)
    (h : ¬(c.Holds y ∧ s.Pass y)) :
    pr (fun γ => (batch c s γ).Holds y) ≤ 1 / (Fintype.card F : ℚ) := by
  by_cases e : ∀ j, gap (s.row j) y = 0
  · have d : gap c y ≠ 0 := fun hz =>
      h ⟨(gap_zero _ _).mp hz, fun j => (gap_zero _ _).mp (e j)⟩
    have none : ∀ γ, ¬(batch c s γ).Holds y := by
      intro γ hv
      have he := (gap_zero _ _).mpr hv
      rw [gap_batch] at he
      exact d (by simpa [e] using he)
    rw [pr_none none]
    positivity
  · obtain ⟨j,hj⟩ := not_forall.mp e
    refine le_trans (pr_mono ?_) (vector_error (gap c y) (fun i => gap (s.row i) y) j hj)
    intro γ hv
    rw [← gap_batch]
    exact (gap_zero _ _).mpr hv

end HinokiOpening
