import HinokiOpening.Folds
import Mathlib.LinearAlgebra.Span.Basic

/-! The tensor-product scalar check for one fixed explanation.
A subspace lets us check vector discrepancies modulo D times the
space of polynomials of degree below k, with no choice of coordinates. -/

set_option autoImplicit false
noncomputable section
open Classical Finset
namespace HinokiOpening

variable {F I : Type} [Field F] [Fintype F]

/-- If a line meets a subspace at two distinct points it lies inside. -/
lemma one_hit (S : Submodule F (Vec F I)) (a b : Vec F I)
    (h : ∃ x : F, a + x • b ∉ S) :
    pr (fun x : F => a + x • b ∈ S) ≤ 1 / (Fintype.card F : ℚ) := by
  suffices H : (univ.filter (fun x : F => a + x • b ∈ S)).card ≤ 1 by
    simpa using pr_count H
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hy).2
  have hb : b ∈ S := by
    apply (S.smul_mem_iff (sub_ne_zero.mpr hxy)).mp
    rw [sub_smul]
    simpa only [add_sub_add_left_eq_sub] using S.sub_mem h₁ h₂
  have ha : a ∈ S := by simpa using S.sub_mem h₁ (S.smul_mem x hb)
  obtain ⟨z,hz⟩ := h
  exact hz (S.add_mem ha (S.smul_mem z hb))

/-- The vector in a particular lane, ordered as in the fold. -/
def lane : (n : ℕ) → Vec F (Lanes I n) → Bits Bool n → Vec F I
  | 0, m, _ => m
  | n+1, m, j => lane n (fun i => m (j 0,i)) (Fin.tail j)

omit [Fintype F] in
lemma lane_bind (n : ℕ) (m : Vec F (Bool × Lanes I n)) (j : Bits Bool n) (x : F) :
    lane n (bind m x) j =
      lane n (fun i => m (false,i)) j +
      x • (lane n (fun i => m (true,i)) j - lane n (fun i => m (false,i)) j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ih (fun p => m (p.1, j 0, p.2)) (Fin.tail j)

omit [Fintype F] in
lemma folded_vertex (n : ℕ) (m : Vec F (Lanes I n)) (j : Bits Bool n) :
    folded n m (fun i => if j i then 1 else 0) = lane n m j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : bind m (if j 0 then 1 else 0) = (fun i => m (j 0,i)) := by
      funext i
      cases h : j 0 <;> simp [bind]
    rw [folded, e, lane]
    exact ih _ (Fin.tail j)

/-- A multilinear extension with a lane outside S lands in S with
probability at most the number of bits divided by the field size. -/
theorem folded_subspace (S : Submodule F (Vec F I)) (n : ℕ)
    (m : Vec F (Lanes I n)) (j : Bits Bool n) (hj : lane n m j ∉ S) :
    pr (fun r => folded n m r ∈ S) ≤ (n : ℚ) / Fintype.card F := by
  induction n with
  | zero =>
    have h : ∀ r : Bits F 0, folded 0 m r ∉ S := fun _ => hj
    rw [pr_none h]
    simp
  | succ n ih =>
    let bad := fun x : F => lane n (bind m x) (Fin.tail j) ∈ S
    have hbad : pr bad ≤ 1 / (Fintype.card F : ℚ) := by
      unfold bad
      simp_rw [lane_bind]
      apply one_hit
      refine ⟨if j 0 then 1 else 0, ?_⟩
      rw [lane] at hj
      cases h : j 0 <;> rw [h] at hj <;> simpa using hj
    rw [← pr_equiv (Fin.consEquiv (fun _ : Fin (n+1) => F))]
    refine le_trans (pr_step _ bad (e := (n : ℚ) / Fintype.card F) (by positivity) ?_) ?_
    · intro x hx
      simpa only [Fin.consEquiv, Equiv.coe_fn_mk, folded, Fin.cons_zero, Fin.tail_cons]
        using ih (bind m x) (Fin.tail j) hx
    · refine le_trans (add_le_add_left hbad _) ?_
      push_cast
      exact le_of_eq (by ring)

/-- For a fixed early candidate, a fresh μ and the same four coins used
by the sumcheck suffice in place of sixteen independent leading scalars.
The offset is fixed before the four coins. -/
theorem tensor_error (S : Submodule F (Vec F I)) (m : Vec F (Lanes I 4))
    (offset : Vec F I) (j : Bits Bool 4) (hj : lane 4 m j ∉ S) :
    pr (fun t : Coins F => offset + t.2 • folded 4 m t.1 ∈ S)
      ≤ 5 / (Fintype.card F : ℚ) := by
  refine le_trans (pr_step _ (fun r => folded 4 m r ∈ S)
    (e := 1 / (Fintype.card F : ℚ)) (by positivity) ?_) ?_
  · intro r hr
    refine one_hit S offset (folded 4 m r) ?_
    by_contra! h
    have h₁ := S.sub_mem (h 1) (h 0)
    rw [one_smul, zero_smul, add_zero, add_sub_cancel_left] at h₁
    exact hr h₁
  · refine le_trans (add_le_add_left (folded_subspace S 4 m j hj) _) ?_
    norm_num
    exact le_of_eq (by ring)

end HinokiOpening
