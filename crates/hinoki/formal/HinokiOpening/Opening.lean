import HinokiOpening.Folds
import HinokiOpening.Batch

/-!
The two-layer arithmetic verifier. The selected message and quotient are
used only to define the error events. Verification never consults them.
The first table is indexed by eight lane bits and the terminal index I.
J and K index the first and second samples, respectively.
-/

set_option autoImplicit false
noncomputable section
open Classical
namespace HinokiOpening

abbrev Child (I : Type) := Lanes I 4
abbrev Root (I : Type) := Lanes (Child I) 4

/-- Ghost state of an early selection. If absent, the vectors are
arbitrary placeholders. A passing test with no selection is charged. -/
structure Selection (F I : Type) where
  present : Prop
  message : Vec F (Lanes I 4)
  quotient : Vec F I

structure Closing (F I K : Type) where
  terminal : Vec F I
  samples : Samples F I K

/-- Fixed after parent responses, before any batching coins. -/
structure Bridge (F I J K : Type) where
  child : Selection F I
  parent : Samples F (Child I) J
  moves : (J → F) → Moves F 4
  close : (J → F) → Coins F → Closing F I K

/-- An adaptive play, with the non-arithmetic coins fixed. -/
structure Game (F I J K : Type) where
  initial : Claim F (Root I)
  root : Selection F (Child I)
  moves : Moves F 4
  bridge : Coins F → Bridge F I J K

abbrev Tape (F J : Type) := Coins F × (J → F) × Coins F

variable {F I J K : Type} [Field F] [Fintype I] [Fintype J]

def Selection.expected (s : Selection F I) (r : Coins F) :=
  output s.message s.quotient r

/-- The error interface only involves samples and message consistency,
never the target of an inner product. -/
def Selection.miss (s : Selection F I) (r : Coins F)
    (samples : Samples F I J) (y : Vec F I) : Prop :=
  samples.Pass y ∧ ¬(s.present ∧ y = s.expected r)

namespace Game

variable (g : Game F I J K)

def first (r : Coins F) : Claim F (Child I) :=
  layer g.initial g.moves r

def middle (r : Coins F) (γ : J → F) : Claim F (Child I) :=
  batch (g.first r) (g.bridge r).parent γ

def last (r : Coins F) (γ : J → F) (s : Coins F) : Claim F I :=
  layer (g.middle r γ) ((g.bridge r).moves γ) s

/-- The verifier has batched the first rows. Only terminal tests remain.
Row authentication is abstracted by the two sample interfaces. -/
def accepts (t : Tape F J) : Prop :=
  let (r, γ, s) := t
  let endMsg := (g.bridge r).close γ s
  (g.last r γ s).Holds endMsg.terminal ∧ endMsg.samples.Pass endMsg.terminal

def invalid : Prop := ¬(g.root.present ∧ g.initial.Holds g.root.message)

def miss₀ (r : Coins F) : Prop :=
  let b := g.bridge r
  g.root.miss r b.parent b.child.message

def miss₁ (t : Tape F J) : Prop :=
  let (r, γ, s) := t
  let b := g.bridge r
  let endMsg := b.close γ s
  b.child.miss s endMsg.samples endMsg.terminal

/-- A false root claim is repaired at the first four rounds or their mix. -/
def firstLucky (r : Coins F) : Prop :=
  g.root.present ∧ (g.first r).Holds (g.root.expected r)

/-- Either the child claim or at least one evaluation is false before batching. -/
def inconsistent (r : Coins F) : Prop :=
  let b := g.bridge r
  ¬((g.first r).Holds b.child.message ∧ b.parent.Pass b.child.message)

def batchLucky (r : Coins F) (γ : J → F) : Prop :=
  g.inconsistent r ∧ (g.middle r γ).Holds (g.bridge r).child.message

def lastLucky (r : Coins F) (γ : J → F) (s : Coins F) : Prop :=
  ¬(g.middle r γ).Holds (g.bridge r).child.message ∧
    (g.last r γ s).Holds ((g.bridge r).child.expected s)

def lucky (t : Tape F J) : Prop :=
  let (r, γ, s) := t
  g.firstLucky r ∨ g.batchLucky r γ ∨ g.lastLucky r γ s

/-- Deterministic reduction, reading an accepting transcript backwards.
A failed parent row equation is handled by the batch, even if the
terminal prover chose the last messages after seeing every batch coin. -/
theorem acceptance_cover (t : Tape F J) (ha : g.accepts t) :
    g.miss₀ t.1 ∨ g.miss₁ t ∨ g.lucky t := by
  rcases t with ⟨r,γ,s⟩
  by_cases h₀ : g.miss₀ r
  · exact Or.inl h₀
  right
  by_cases h₁ : g.miss₁ (r,γ,s)
  · exact Or.inl h₁
  right
  obtain ⟨ht, hs⟩ := ha
  have e₁ : ((g.bridge r).close γ s).terminal = (g.bridge r).child.expected s :=
    (of_not_not (fun hn => h₁ ⟨hs, hn⟩)).2
  rw [e₁] at ht
  by_cases hm : (g.middle r γ).Holds (g.bridge r).child.message
  · by_cases hi : g.inconsistent r
    · exact Or.inr (Or.inl ⟨hi, hm⟩)
    unfold inconsistent at hi
    obtain ⟨hc,hp⟩ := of_not_not hi
    have he : g.root.present ∧ (g.bridge r).child.message = g.root.expected r :=
      of_not_not (fun hn => h₀ ⟨hp, hn⟩)
    exact Or.inl ⟨he.1, he.2 ▸ hc⟩
  · exact Or.inr (Or.inr ⟨hm, ht⟩)

variable [Fintype F]

omit [Fintype J] in
theorem first_bound (h : g.invalid) :
    pr g.firstLucky ≤ 9 / (Fintype.card F : ℚ) := by
  by_cases hp : g.root.present
  · exact le_trans (pr_mono (fun _ hr => hr.2))
      (layer_error g.initial g.root.message g.root.quotient g.moves (fun hv => h ⟨hp,hv⟩))
  · rw [pr_none (fun _ hr => hp hr.1)]
    positivity

variable [DecidableEq J]

theorem batch_bound (r : Coins F) :
    pr (g.batchLucky r) ≤ 1 / (Fintype.card F : ℚ) := by
  by_cases hi : g.inconsistent r
  · exact le_trans (pr_mono (fun _ h => h.2))
      (batch_error (g.first r) (g.bridge r).parent (g.bridge r).child.message hi)
  · rw [pr_none (fun _ h => hi h.1)]
    positivity

omit [DecidableEq J] in
theorem last_bound (r : Coins F) (γ : J → F) :
    pr (g.lastLucky r γ) ≤ 9 / (Fintype.card F : ℚ) := by
  by_cases hm : (g.middle r γ).Holds (g.bridge r).child.message
  · rw [pr_none (fun _ h => h.1 hm)]
    positivity
  · exact le_trans (pr_mono (fun _ h => h.2))
      (layer_error (g.middle r γ) (g.bridge r).child.message (g.bridge r).child.quotient
        ((g.bridge r).moves γ) hm)

/-- All eight quadratic rounds, both mixes, and the whole query batch. -/
theorem arithmetic_bound (h : g.invalid) :
    pr g.lucky ≤ 19 / (Fintype.card F : ℚ) := by
  refine le_trans (pr_step _ g.firstLucky (e := 10 / (Fintype.card F : ℚ))
    (by positivity) ?_) ?_
  · intro r hr
    refine le_trans (pr_step _ (g.batchLucky r) (e := 9 / (Fintype.card F : ℚ))
      (by positivity) ?_) ?_
    · intro γ hγ
      apply le_trans _ (g.last_bound r γ)
      exact pr_mono (fun _ hl => (Or.resolve_left (Or.resolve_left hl hr) hγ))
    · exact le_trans (add_le_add_left (g.batch_bound r) _) (le_of_eq (by ring))
  · exact le_trans (add_le_add_left (g.first_bound h) _) (le_of_eq (by ring))

end Game

/- Auxiliary public coins can include sampling tapes and polynomial
challenges. Average over them last in the arithmetic estimate. -/
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] [Fintype F] [DecidableEq J]

/-- Conditional two-layer soundness. The two hypotheses bound only the
failures of the authenticated polynomial tests, not arithmetic success.
Neither hypothesis conditions on acceptance or on the other test. -/
theorem opening_soundness (game : Ω → Game F I J K) (ε₀ ε₁ : ℚ)
    (h₀ : pr (fun t : Ω × Coins F => (game t.1).miss₀ t.2) ≤ ε₀)
    (h₁ : pr (fun t : Ω × Tape F J => (game t.1).miss₁ t.2) ≤ ε₁) :
    pr (fun t : Ω × Tape F J => (game t.1).accepts t.2 ∧ (game t.1).invalid)
      ≤ ε₀ + ε₁ + 19 / (Fintype.card F : ℚ) := by
  let a := fun t : Ω × Tape F J => (game t.1).miss₀ t.2.1
  let b := fun t : Ω × Tape F J => (game t.1).miss₁ t.2
  let c := fun t : Ω × Tape F J => (game t.1).lucky t.2 ∧ (game t.1).invalid
  have ha : pr a ≤ ε₀ := by
    rw [← pr_prod_fst (B := (J → F) × Coins F),
      ← pr_equiv (Equiv.prodAssoc Ω (Coins F) ((J → F) × Coins F)).symm] at h₀
    exact h₀
  have hc : pr c ≤ 19 / (Fintype.card F : ℚ) := by
    apply pr_each _ (by positivity)
    intro ω
    by_cases hi : (game ω).invalid
    · exact le_trans (pr_mono (fun _ h => h.1)) ((game ω).arithmetic_bound hi)
    · rw [pr_none (fun _ h => hi h.2)]
      positivity
  refine le_trans (pr_mono ?_) (le_trans (pr_union (fun t => a t ∨ b t) c)
    (add_le_add (le_trans (pr_union a b) (add_le_add ha h₁)) hc))
  rintro ⟨ω,t⟩ ⟨hacc,hi⟩
  rcases (game ω).acceptance_cover t hacc with h|h|h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨h,hi⟩

end HinokiOpening
