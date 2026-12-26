import HinokiOpening.Completeness

/-!
Connect the abstract linear equations to one evaluation site.
The low bit is the outermost Boolean coordinate. All evaluations use
the supplied basis vector, so no monomial-basis assumption is needed.
-/

set_option autoImplicit false
noncomputable section
open Classical Finset
namespace HinokiOpening

variable {F I : Type} [Field F]

/-- A product of the Boolean interpolation weights, one per lane bit. -/
def chi : (n : ℕ) → Bits F n → Lanes Unit n → F
  | 0, _, _ => 1
  | n+1, r, j =>
    (if (j : Bool × Lanes Unit n).1 then r 0 else 1 - r 0) *
      chi n (Fin.tail r) (j : Bool × Lanes Unit n).2

def entry : (n : ℕ) → Lanes Unit n → I → Lanes I n
  | 0, _, i => i
  | n+1, j, i => ((j : Bool × Lanes Unit n).1, entry n (j : Bool × Lanes Unit n).2 i)

/-- The codeword at a site with basis vector w. -/
def encoded [Fintype I] (n : ℕ) (m : Vec F (Lanes I n)) (w : Vec F I) :
    Vec F (Lanes Unit n) :=
  fun j => dot w (fun i => m (entry n j i))

lemma tensor_expansion (n : ℕ) (m : Vec F (Lanes I n)) (r : Bits F n) (i : I) :
    folded n m r i = ∑ j, chi n r j * m (entry n j i) := by
  induction n with
  | zero =>
    change m i = ∑ _ : Unit, (1 : F) * m i
    simp
  | succ n ih =>
    rw [folded, ih]
    let f := fun j : Bool × Lanes Unit n =>
      (if j.1 then r 0 else 1 - r 0) * chi n (Fin.tail r) j.2 * m (j.1,entry n j.2 i)
    change _ = ∑ j, f j
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [bind, f, Bool.false_eq_true, if_false, if_true]
    ring

variable [Fintype I]

lemma dot_folded (n : ℕ) (m : Vec F (Lanes I n)) (r : Bits F n) (w : Vec F I) :
    dot w (folded n m r) = dot (chi n r) (encoded n m w) := by
  unfold encoded dot
  simp_rw [tensor_expansion, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

/-- Verifier coefficients cᵢ = hᵢ + g μ χᵢ, evaluated at one site. -/
def rowCoeffs (h : Vec F (Lanes Unit 4)) (g : F) (r : Coins F) :=
  fun i => h i + g * r.2 * chi 4 r.1 i

/-- The evaluation claim used for batching or terminal verification. -/
def rowClaim (w : Vec F I) (h row : Vec F (Lanes Unit 4)) (g pin : F) (r : Coins F) :
    Claim F I :=
  ⟨w, (dot (rowCoeffs h g r) row - pin) / g⟩

lemma row_iff (w : Vec F I) (h row : Vec F (Lanes Unit 4)) (g pin : F)
    (r : Coins F) (y : Vec F I) (hg : g ≠ 0) :
    (rowClaim w h row g pin r).Holds y ↔
      dot (rowCoeffs h g r) row = g * dot w y + pin := by
  change (_ / g = dot w y) ↔ _
  rw [div_eq_iff hg, sub_eq_iff_eq_add, mul_comm]

/-- At each site, the ordinary quotient identity implies the exact
row check for the new folded-and-mixed output. -/
theorem row_honest (w : Vec F I) (m : Vec F (Lanes I 4)) (z : Vec F I)
    (h : Vec F (Lanes Unit 4)) (g pin : F) (r : Coins F) (hg : g ≠ 0)
    (hq : dot h (encoded 4 m w) = g * dot w z + pin) :
    rowClaim w h (encoded 4 m w) g pin r = ⟨w, dot w (output m z r)⟩ := by
  have he : dot (rowCoeffs h g r) (encoded 4 m w) =
      dot h (encoded 4 m w) + g * r.2 * dot (chi 4 r.1) (encoded 4 m w) := by
    unfold dot rowCoeffs
    simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have hv := (row_iff w h (encoded 4 m w) g pin r (output m z r) hg).mpr (by
    rw [he, hq, ← dot_folded, output, dot_mix]
    ring)
  exact congrArg (Claim.mk w) hv

/-- A single omitted lane is determined by the sampled equation if
the verifier has found a nonzero coefficient at that site. -/
lemma recover_lane {A : Type} [Fintype A] [DecidableEq A]
    (c row : Vec F A) (j : A) (value : F) (hj : c j ≠ 0) (hv : dot c row = value) :
    row j = (value - dot c (fun i => if i = j then 0 else row i)) / c j := by
  rw [eq_div_iff hj, ← hv, mul_comm]
  have hmask : dot c row - dot c (fun i => if i = j then 0 else row i) =
      ∑ i, if i = j then c i * row i else 0 := by
    unfold dot
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i = j <;> simp [h]
  rw [hmask, sum_ite_eq', if_pos (mem_univ _)]

end HinokiOpening
