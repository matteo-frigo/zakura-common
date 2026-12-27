import HinokiOpening.Opening
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! Sampling without replacement from a fixed oracle. -/

set_option autoImplicit false
noncomputable section
open Classical Finset
namespace HinokiOpening

/-- Exactly t distinct sites, with the uniform subset distribution. -/
abbrev Query (n t : ℕ) := ↥((univ : Finset (Fin n)).powersetCard t)

lemma query_count (n t : ℕ) : Fintype.card (Query n t) = n.choose t := by
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

lemma query_nonempty {n t : ℕ} (ht : t ≤ n) : Nonempty (Query n t) := by
  rw [← Fintype.card_pos_iff, query_count]
  exact Nat.choose_pos ht

/-- The full list of implied linear equations, one per site. -/
abbrev Table (F I : Type) (n : ℕ) := Fin n → Claim F I

variable {F I : Type} {n t : ℕ}

def index (Q : Query n t) : Fin t ≃ ↥Q.val :=
  (equivFinOfCardEq (mem_powersetCard.mp Q.property).2).symm

def sample (T : Table F I n) (Q : Query n t) : Samples F I (Fin t) :=
  ⟨fun j => T (index Q j).val⟩

def sampling (n t a : ℕ) : ℚ :=
  ((a - 1).choose t : ℚ) / n.choose t

lemma sampling_nonneg (n t a : ℕ) : 0 ≤ sampling n t a := by
  unfold sampling
  positivity

variable [Field F] [Fintype I]

def agreement (T : Table F I n) (y : Vec F I) : Finset (Fin n) :=
  univ.filter fun i => (T i).Holds y

lemma pass_iff (T : Table F I n) (y : Vec F I) (Q : Query n t) :
    (sample T Q).Pass y ↔ Q.val ⊆ agreement T y := by
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := (index Q).surjective ⟨i,hi⟩
    have hh : (T (index Q j).val).Holds y := h j
    rw [hj] at hh
    exact mem_filter.mpr ⟨mem_univ _, hh⟩
  · intro h j
    exact (mem_filter.mp (h (index Q j).property)).2

/-- Below threshold, the count of accepted samples is bounded by the
number of t-subsets of the agreement set. There is no independence
assumption between different sampled sites. -/
theorem small_agreement (T : Table F I n) (y : Vec F I) (t a : ℕ) :
    pr (fun Q : Query n t =>
      (agreement T y).card < a ∧ (sample T Q).Pass y) ≤ sampling n t a := by
  by_cases ha : (agreement T y).card < a
  · unfold pr sampling
    rw [query_count]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Nat.cast_le]
    refine le_trans ?_ (Nat.choose_le_choose t (show (agreement T y).card ≤ a-1 by omega))
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun Q : Query n t => Q.val)
    · intro Q hQ
      simp only [Finset.mem_coe, Finset.mem_filter] at hQ
      exact mem_powersetCard.mpr ⟨(pass_iff _ _ _).mp hQ.2.2,
        (mem_powersetCard.mp Q.property).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  · rw [pr_none (fun _ h => ha h.1)]
    exact sampling_nonneg _ _ _

/-- A large-agreement failure is defined before sampling any sites. -/
def Selection.large (s : Selection F I) (r : Coins F) (T : Table F I n)
    (y : Vec F I) (a : ℕ) : Prop :=
  a ≤ (agreement T y).card ∧ ¬(s.present ∧ y = s.expected r)

lemma sampling_split (s : Selection F I) (r : Coins F) (T : Table F I n)
    (y : Vec F I) (Q : Query n t) (a : ℕ) (h : s.miss r (sample T Q) y) :
    s.large r T y a ∨ ((agreement T y).card < a ∧ (sample T Q).Pass y) := by
  rcases le_or_gt a (agreement T y).card with h'|h'
  · exact Or.inl ⟨h', h.2⟩
  · exact Or.inr ⟨h', h.1⟩

lemma pr_right {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (p : A × B → Prop) {e : ℚ} (he : 0 ≤ e)
    (h : ∀ b, pr (fun a => p (a,b)) ≤ e) : pr p ≤ e := by
  rw [← pr_equiv (Equiv.prodComm B A)]
  exact pr_each _ he h

end HinokiOpening
