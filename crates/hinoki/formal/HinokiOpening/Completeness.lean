import HinokiOpening.Protocol

/-! A constructive honest strategy for the algebraic protocol.
The ideal table supplies genuine evaluations of the intended output.
All challenge values and query sets are allowed. -/

set_option autoImplicit false
noncomputable section
open Classical
namespace HinokiOpening

variable {F I J : Type} [Field F] [Fintype I]

/-- Honest coefficients at each node and the true quotient evaluation
at each leaf. In particular the leaf does not see the mixing coin. -/
def honestTree (z : Vec F I) :
    (n : ℕ) → Vec F (Lanes I n) → Vec F (Lanes I n) → Moves F n
  | 0, w, _ => dot (F := F) (I := I) w z
  | n+1, w, m => (honest w m, fun x => honestTree z n (bind w x) (bind m x))

lemma honest_play (z : Vec F I) (n : ℕ) (c : Claim F (Lanes I n))
    (m : Vec F (Lanes I n)) (r : Bits F n) (hc : c.Holds m) :
    (play n c (honestTree z n c.w m) r).1.Holds (folded n m r) ∧
    (play n c (honestTree z n c.w m) r).2 =
      dot (play n c (honestTree z n c.w m) r).1.w z := by
  induction n with
  | zero => exact ⟨hc, rfl⟩
  | succ n ih =>
    have hs : (step c (honest c.w m) (r 0)).Holds (bind m (r 0)) := by
      change update c.t (honest c.w m) (r 0) = dot (bind c.w (r 0)) (bind m (r 0))
      rw [show c.t = dot c.w m from hc]
      exact honest_eval c.w m (r 0)
    exact ih _ _ (Fin.tail r) hs

lemma honest_layer (c : Claim F (Lanes I 4)) (m : Vec F (Lanes I 4))
    (z : Vec F I) (r : Coins F) (hc : c.Holds m) :
    (layer c (honestTree z 4 c.w m) r).Holds (output m z r) := by
  obtain ⟨hs,hv⟩ := honest_play z 4 c m r.1 hc
  unfold Claim.Holds at hs ⊢
  simp only [layer, output, dot_mix, hs, hv]

lemma honest_batch [Fintype J] (c : Claim F I) (s : Samples F I J)
    (y : Vec F I) (γ : J → F) (hc : c.Holds y) (hs : s.Pass y) :
    (batch c s γ).Holds y := by
  have h : ∀ j, gap (s.row j) y = 0 := fun j => (gap_zero _ _).mpr (hs j)
  rw [← gap_zero, gap_batch, (gap_zero _ _).mpr hc]
  simp [h]

variable {n t m u : ℕ}

/-- An ideal evaluation table for arbitrary public basis vectors. -/
def evalRows (basis : Fin n → Vec F I) (y : Vec F I) : Table F I n :=
  fun i => ⟨basis i, dot (basis i) y⟩

lemma genuine (basis : Fin n → Vec F I) (y : Vec F I) (Q : Query n t) :
    (sample (evalRows basis y) Q).Pass y := fun _ => rfl

/-- An initial packed message, the quotient at each layer and the
basis used to evaluate each output. -/
structure Witness (F I : Type) (n m : ℕ) where
  message : Vec F (Root I)
  z₀ : Vec F (Child I)
  z₁ : Coins F → Vec F I
  parentBasis : Fin n → Vec F (Child I)
  finalBasis : Fin m → Vec F I

namespace Witness

variable (v : Witness F I n m) (c : Claim F (Root I))

def y (r : Coins F) : Vec F (Child I) := output v.message v.z₀ r

def firstMoves := honestTree v.z₀ 4 c.w v.message

def mid (r : Coins F) (Q : Query n t) (γ : Fin t → F) : Claim F (Child I) :=
  batch (layer c (v.firstMoves c) r) (sample (evalRows v.parentBasis (v.y r)) Q) γ

def schedule (t : ℕ) : Schedule F I n t m where
  initial := c
  root := ⟨True, v.message, v.z₀⟩
  moves := v.firstMoves c
  child r := ⟨True, v.y r, v.z₁ r⟩
  parent r := evalRows v.parentBasis (v.y r)
  second r Q γ := honestTree (v.z₁ r) 4 (v.mid c r Q γ).w (v.y r)
  terminal r _ _ s := output (v.y r) (v.z₁ r) s
  finalRows r _ _ s := evalRows v.finalBasis (output (v.y r) (v.z₁ r) s)

/-- No exceptional arithmetic or sampling coins for honest ideal rows. -/
theorem completeness (hc : c.Holds v.message) (Q : Query n t) (R : Query m u)
    (coins : Tape F (Fin t)) :
    ((v.schedule c t).game Q R).accepts coins := by
  rcases coins with ⟨r,γ,s⟩
  have h₀ := honest_layer c v.message v.z₀ r hc
  have hm : (v.mid c r Q γ).Holds (v.y r) :=
    honest_batch _ _ _ γ h₀ (genuine v.parentBasis (v.y r) Q)
  exact ⟨honest_layer (v.mid c r Q γ) (v.y r) (v.z₁ r) s hm,
    genuine v.finalBasis (output (v.y r) (v.z₁ r) s) R⟩

end Witness
end HinokiOpening
