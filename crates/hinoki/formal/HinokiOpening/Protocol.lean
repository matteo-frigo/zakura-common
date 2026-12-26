import HinokiOpening.Sampling

/-!
A typed schedule for two independent, uniform sets of sampled columns.
Both the first candidate output and the first table of implied equations
are fixed before the parent query. The final message and the last table
are fixed before the terminal query. The continuation in between sees
every earlier coin.
-/

set_option autoImplicit false
noncomputable section
open Classical
namespace HinokiOpening

structure Schedule (F I : Type) (n t m : ℕ) where
  initial : Claim F (Root I)
  root : Selection F (Child I)
  moves : Moves F 4
  child : Coins F → Selection F I
  parent : Coins F → Table F (Child I) n
  second : Coins F → Query n t → (Fin t → F) → Moves F 4
  terminal : Coins F → Query n t → (Fin t → F) → Coins F → Vec F I
  finalRows : Coins F → Query n t → (Fin t → F) → Coins F → Table F I m

variable {F I Ω : Type} {n t m u : ℕ}
abbrev Outer (Ω : Type) (n t m u : ℕ) := Ω × Query n t × Query m u
abbrev Full (Ω F : Type) (n t m u : ℕ) := Outer Ω n t m u × Tape F (Fin t)

/-- Specialize to a fixed pair of samples. Neither is revealed to the
prover functions before its turn in the schedule. -/
def Schedule.game (p : Schedule F I n t m) (Q : Query n t) (R : Query m u) :
    Game F I (Fin t) (Fin u) where
  initial := p.initial
  root := p.root
  moves := p.moves
  bridge r := {
    child := p.child r
    parent := sample (p.parent r) Q
    moves := p.second r Q
    close := fun γ s => ⟨p.terminal r Q γ s, sample (p.finalRows r Q γ s) R⟩
  }

variable (plan : Ω → Schedule F I n t m)

def instantiate (x : Outer Ω n t m u) : Game F I (Fin t) (Fin u) :=
  (plan x.1).game x.2.1 x.2.2

variable [Field F] [Fintype I]

/-- This event needs no query sets. -/
def parentException (a : ℕ) (v : Ω × Coins F) : Prop :=
  let p := plan v.1
  p.root.large v.2 (p.parent v.2) (p.child v.2).message a

/-- This event can depend on the parent query, never the terminal query. -/
def childException (b : ℕ) (v : (Ω × Query n t) × Tape F (Fin t)) : Prop :=
  let (r,γ,s) := v.2
  let p := plan v.1.1
  let Q := v.1.2
  (p.child r).large s (p.finalRows r Q γ s) (p.terminal r Q γ s) b

def failure (v : Full Ω F n t m u) : Prop :=
  (instantiate plan v.1).accepts v.2 ∧ (instantiate plan v.1).invalid

variable [Fintype Ω] [Nonempty Ω] [Fintype F]

/-- Ignore an independent set of coins inserted in the middle of a tape. -/
lemma pr_skip {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty B]
    (p : A × C → Prop) :
    pr (fun v : (A × B) × C => p (v.1.1,v.2)) = pr p := by
  rw [← pr_prod_fst (B := B) p]
  let e : (A × B) × C ≃ (A × C) × B :=
    ⟨fun v => ((v.1.1,v.2),v.1.2), fun v => ((v.1.1,v.2),v.1.2),
     fun _ => rfl, fun _ => rfl⟩
  exact pr_equiv e (fun v => p v.1)

lemma parent_bound (ht : t ≤ n) (hu : u ≤ m) (a : ℕ) :
    pr (fun v : Outer Ω n t m u × Coins F => (instantiate plan v.1).miss₀ v.2)
    ≤ pr (parentException plan a) + sampling n t a := by
  haveI := query_nonempty ht
  haveI := query_nonempty hu
  let big := fun v : Outer Ω n t m u × Coins F => parentException plan a (v.1.1,v.2)
  let small := fun v : Outer Ω n t m u × Coins F =>
    let p := plan v.1.1
    let y := (p.child v.2).message
    (agreement (p.parent v.2) y).card < a ∧ (sample (p.parent v.2) v.1.2.1).Pass y
  have hb : pr big = pr (parentException plan a) :=
    pr_skip (B := Query n t × Query m u) _
  have hs : pr small ≤ sampling n t a := by
    apply pr_right _ (sampling_nonneg _ _ _)
    intro r
    apply pr_each _ (sampling_nonneg _ _ _)
    intro ω
    apply pr_right _ (sampling_nonneg _ _ _)
    intro _
    exact small_agreement ((plan ω).parent r) ((plan ω).child r).message t a
  refine le_trans (pr_mono ?_) (le_trans (pr_union big small) (add_le_add (le_of_eq hb) hs))
  rintro ⟨⟨ω,Q,R⟩,r⟩ h
  exact sampling_split (plan ω).root r ((plan ω).parent r) ((plan ω).child r).message Q a h

lemma child_bound (ht : t ≤ n) (hu : u ≤ m) (b : ℕ) :
    pr (fun v : Full Ω F n t m u => (instantiate plan v.1).miss₁ v.2)
    ≤ pr (childException plan b) + sampling m u b := by
  haveI := query_nonempty ht
  haveI := query_nonempty hu
  let big := fun v : Full Ω F n t m u =>
    childException plan b ((v.1.1,v.1.2.1),v.2)
  let small := fun v : Full Ω F n t m u =>
    let p := plan v.1.1
    let (r,γ,s) := v.2
    let Q := v.1.2.1
    let y := p.terminal r Q γ s
    let T := p.finalRows r Q γ s
    (agreement T y).card < b ∧ (sample T v.1.2.2).Pass y
  have hb : pr big = pr (childException plan b) := by
    let e := Equiv.prodCongr (Equiv.prodAssoc Ω (Query n t) (Query m u)).symm
      (Equiv.refl (Tape F (Fin t)))
    exact (pr_equiv e (fun v => childException plan b (v.1.1,v.2))).trans
      (pr_skip (B := Query m u) _)
  have hs : pr small ≤ sampling m u b := by
    apply pr_right _ (sampling_nonneg _ _ _)
    rintro ⟨r,γ,s⟩
    apply pr_each _ (sampling_nonneg _ _ _)
    intro ω
    apply pr_each _ (sampling_nonneg _ _ _)
    intro Q
    exact small_agreement ((plan ω).finalRows r Q γ s) ((plan ω).terminal r Q γ s) u b
  refine le_trans (pr_mono ?_) (le_trans (pr_union big small) (add_le_add (le_of_eq hb) hs))
  rintro ⟨⟨ω,Q,R⟩,r,γ,s⟩ h
  exact sampling_split ((plan ω).child r) s ((plan ω).finalRows r Q γ s)
    ((plan ω).terminal r Q γ s) R b h

/-- Only the large-agreement terms remain. Both hypergeometric errors
are derived here, including the adaptive child statement. -/
theorem sampled_soundness (ht : t ≤ n) (hu : u ≤ m) (a b : ℕ) :
    pr (failure (u := u) plan) ≤
      pr (parentException plan a) + pr (childException plan b) +
      (sampling n t a + sampling m u b + 19 / (Fintype.card F : ℚ)) := by
  haveI := query_nonempty ht
  haveI := query_nonempty hu
  unfold failure
  have ht0 := parent_bound plan ht hu a
  have ht1 := child_bound plan ht hu b
  have hr := opening_soundness (instantiate (u := u) plan)
    (pr (parentException plan a) + sampling n t a)
    (pr (childException plan b) + sampling m u b) ht0 ht1
  have arrange : ∀ x y z w e : ℚ, x + y + (z + w) + e = x + z + (y + w + e) := by
    intros
    ring
  rw [arrange] at hr
  exact hr

end HinokiOpening
