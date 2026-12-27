import HinokiOpening.Protocol

/-! The bridge from the logical base-field claim to the paired claim.
The matrix can be arbitrary, including the two seeded Hankel streams.
No assumption about its distribution or rank is required for correctness. -/

set_option autoImplicit false
noncomputable section
open Finset
namespace HinokiOpening

variable {F E I J K P : Type} [Field F] [CharP F 2] [Field E]
  [Fintype I] [Fintype J] [Fintype K] [Fintype P]

/-- Pads, masked data, then a zero suffix. -/
def masked (C : I → J → F) (r : J → F) (m : I → F) : J ⊕ I ⊕ K → F :=
  Sum.elim r (Sum.elim (fun i => m i + dot (C i) r) (fun _ => 0))

def dual (C : I → J → F) (w : I → F) : J ⊕ I ⊕ K → F :=
  Sum.elim (fun j => dot w (fun i => C i j)) (Sum.elim w (fun _ => 0))

lemma mask_dot (C : I → J → F) (r : J → F) (w m : I → F) :
    dot (dual (K := K) C w) (masked C r m) = dot w m := by
  have h : (2 : F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
  simp only [dot, dual, masked, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    zero_mul, sum_const_zero, add_zero, mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm (s := univ (α := J))]
  linear_combination (∑ i, ∑ j, w i * (C i j * r j)) * h

/-- In the basis 1,β the high coordinate of the product with weight
(u+v)+βu is ux+vy. This uses β²=β+A. -/
def pair (ι : F →+* E) (β : E) (x y : F) : E := ι x + β * ι y

lemma pair_mul (ι : F →+* E) (β : E) (A : F) (hβ : β^2 = β + ι A)
    (u v x y : F) :
    pair ι β (u+v) u * pair ι β x y =
      pair ι β ((u+v)*x + A*u*y) (u*x + v*y) := by
  have h : (2 : E) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg ι (show (2 : F) = 0 by simpa using (CharP.cast_eq_zero F 2))
  simp only [pair, map_add, map_mul]
  linear_combination (ι u * ι y) * hβ + (β * ι u * ι y) * h

def packMessage (ι : F →+* E) (β : E) (m : Bool × P → F) : P → E :=
  fun i => pair ι β (m (false,i)) (m (true,i))

def packWeight (ι : F →+* E) (β : E) (w : Bool × P → F) : P → E :=
  fun i => pair ι β (w (false,i) + w (true,i)) (w (false,i))

lemma pack_dot (ι : F →+* E) (β : E) (A : F) (hβ : β^2 = β + ι A)
    (w m : Bool × P → F) :
    ∃ low, dot (packWeight ι β w) (packMessage ι β m) = pair ι β low (dot w m) := by
  refine ⟨∑ i, ((w (false,i) + w (true,i)) * m (false,i) + A * w (false,i) * m (true,i)), ?_⟩
  simp only [dot, packWeight, packMessage, pair_mul ι β A hβ]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pair, map_add, map_sum, sum_add_distrib, ← mul_sum]
  ring

/-- With unique coordinates, some choice of the transmitted low word
satisfies the paired claim exactly when the original logical claim holds.
The reindexing accounts for the order of the words and the zero suffix. -/
theorem packed_claim_iff (ι : F →+* E) (β : E) (A : F) (hβ : β^2 = β + ι A)
    (unique : ∀ a b c d, pair ι β a b = pair ι β c d → b = d)
    (e : Bool × P ≃ J ⊕ I ⊕ K) (C : I → J → F) (r : J → F) (w m : I → F) (target : F) :
    (∃ low, dot (packWeight ι β (dual C w ∘ e)) (packMessage ι β (masked C r m ∘ e)) =
      pair ι β low target) ↔ dot w m = target := by
  obtain ⟨z,hz⟩ := pack_dot ι β A hβ (dual C w ∘ e) (masked C r m ∘ e)
  have he : dot (dual C w ∘ e) (masked C r m ∘ e) =
      dot (dual (K := K) C w) (masked C r m) :=
    Equiv.sum_comp e (fun i => dual C w i * masked C r m i)
  rw [he, mask_dot] at hz
  constructor
  · rintro ⟨a,ha⟩
    exact unique _ _ _ _ (hz.symm.trans ha)
  · intro h
    exact ⟨z, h ▸ hz⟩

variable {Ω L : Type} [Fintype Ω] [Fintype L] [Fintype E] {n t m u : ℕ}

/-- Lift either payment bound to the logical input. If the root is present,
its selected message must encode the claimed witness with its actual pads.
The verifier can see any low coordinate, including a dishonest one. -/
theorem logical_bound (ι : F →+* E) (β : E) (A : F) (hβ : β^2 = β + ι A)
    (unique : ∀ a b c d, pair ι β a b = pair ι β c d → b = d)
    (e : Bool × Root L ≃ J ⊕ I ⊕ K)
    (plan : Ω → Schedule E L n t m)
    (C : Ω → I → J → F) (r : Ω → J → F) (w data : Ω → I → F)
    (low target : Ω → F)
    (hw : ∀ o, (plan o).initial.w = packWeight ι β (dual (C o) (w o) ∘ e))
    (ht : ∀ o, (plan o).initial.t = pair ι β (low o) (target o))
    (hm : ∀ o, (plan o).root.present →
      (plan o).root.message = packMessage ι β (masked (C o) (r o) (data o) ∘ e))
    (ε : ℚ) (bound : pr (failure (u := u) plan) ≤ ε) :
    pr (fun v : Full Ω E n t m u =>
      (instantiate plan v.1).accepts v.2 ∧
      ¬((plan v.1.1).root.present ∧ dot (w v.1.1) (data v.1.1) = target v.1.1)) ≤ ε := by
  refine (pr_mono ?_).trans bound
  rintro ⟨⟨o,Q,R⟩,coins⟩ ⟨ha,hbad⟩
  refine ⟨ha, ?_⟩
  change ¬((plan o).root.present ∧ (plan o).initial.Holds (plan o).root.message)
  rintro ⟨hp,hc⟩
  unfold Claim.Holds at hc
  rw [hw, ht, hm o hp] at hc
  exact hbad ⟨hp, (packed_claim_iff ι β A hβ unique e (C o) (r o) (w o) (data o)
    (target o)).mp ⟨low o,hc.symm⟩⟩

end HinokiOpening
