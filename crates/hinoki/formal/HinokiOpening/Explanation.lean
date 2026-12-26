import HinokiOpening.Protocol
import HinokiOpening.Tensor

/-! Reduce the remaining large-agreement terms to an early explanation
and a polynomial identity. The common multiplier is represented by an
injective linear map between coefficient spaces. Its range is the set
of multiples with a quotient of the allowed degree.
-/

set_option autoImplicit false
noncomputable section
open Classical
namespace HinokiOpening

variable {F I D : Type} [Field F]

/-- A fixed candidate rational tuple. In the polynomial application,
den is multiplication by the common denominator, num the lane numerators,
and offset is the result of exact division by g after removing the pin. -/
structure Explanation (F I D : Type) [Field F] where
  den : Vec F I →ₗ[F] Vec F D
  inj : Function.Injective den
  num : Vec F (Lanes D 4)
  offset : Vec F D

/-- The image condition is lane-wise, before drawing the sumcheck coins. -/
def Explanation.proper (e : Explanation F I D) : Prop :=
  ∀ j, lane 4 e.num j ∈ LinearMap.range e.den

/-- If the explanation factors, the early selection is its quotient
and its offset agrees with the claimed remainder. -/
def Explanation.matchesSelection (e : Explanation F I D) (s : Selection F I) : Prop :=
  e.proper → s.present ∧ e.offset = e.den s.quotient ∧
    ∀ j, lane 4 e.num j = e.den (lane 4 s.message j)

/-- The cleared row identity, after cancellation of g. -/
def Explanation.identity (e : Explanation F I D) (r : Coins F) (y : Vec F I) : Prop :=
  e.den y = e.offset + r.2 • folded 4 e.num r.1

def Explanation.escape (e : Explanation F I D) (r : Coins F) : Prop :=
  ¬e.proper ∧ e.offset + r.2 • folded 4 e.num r.1 ∈ LinearMap.range e.den

/-- Folding commutes with a fixed linear map, including multiplication
by a common denominator. -/
lemma map_folded (L : Vec F I →ₗ[F] Vec F D) (n : ℕ)
    (m : Vec F (Lanes I n)) (w : Vec F (Lanes D n))
    (h : ∀ j, lane n w j = L (lane n m j)) (r : Bits F n) :
    folded n w r = L (folded n m r) := by
  induction n with
  | zero => exact h (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [folded, folded]
    apply ih
    intro j
    have edge (b : Bool) :
        lane n (fun i => w (b,i)) j = L (lane n (fun i => m (b,i)) j) := by
      simpa only [lane, Fin.cons_zero, Fin.tail_cons] using
        h (Fin.cons b j)
    rw [lane_bind, lane_bind, edge, edge, map_add, map_smul, map_sub]

/-- Deterministic decomposition of a large-agreement failure. The
identity must fail or a fixed improper explanation passed the scalar test. -/
lemma Explanation.reduce (e : Explanation F I D) (s : Selection F I)
    (hs : e.matchesSelection s) (r : Coins F) (y : Vec F I)
    (h : ¬(s.present ∧ y = s.expected r)) (hi : e.identity r y) :
    e.escape r := by
  refine ⟨?_, ⟨y,hi⟩⟩
  intro hp
  obtain ⟨present,off,num⟩ := hs hp
  apply h
  refine ⟨present,e.inj ?_⟩
  have hmix : s.expected r = r.2 • folded 4 s.message r.1 + s.quotient := rfl
  rw [hmix, map_add, map_smul, hi, off, map_folded e.den 4 _ _ num, add_comm]

variable [Fintype F]

theorem Explanation.escape_bound (e : Explanation F I D) :
    pr e.escape ≤ 5 / (Fintype.card F : ℚ) := by
  by_cases hp : e.proper
  · have none : ∀ r, ¬e.escape r := fun _ h => h.1 hp
    rw [pr_none none]
    positivity
  · obtain ⟨j,hj⟩ := not_forall.mp hp
    exact le_trans (pr_mono (fun _ h => h.2))
      (tensor_error (LinearMap.range e.den) e.num e.offset j hj)

end HinokiOpening
