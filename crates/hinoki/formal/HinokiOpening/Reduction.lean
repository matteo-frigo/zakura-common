import HinokiOpening.Explanation

/-! Compose the arithmetic, sampling, and tensor bounds. -/

set_option autoImplicit false
noncomputable section
open Classical
namespace HinokiOpening

variable {F I Ω D E : Type} [Field F] {n t m u : ℕ}

/-- The candidates cannot depend on their own lane or mixing coins.
The second candidate can depend on the first layer's coins but must
be fixed before even the first query set. -/
structure Candidates (F I Ω D E : Type) [Field F] where
  parent : Ω → Explanation F (Child I) D
  child : Ω → Coins F → Explanation F I E

variable [Fintype I]

/-- Remaining local obligation at high agreement. No scalar target,
sumcheck correctness or acceptance event occurs in this definition. -/
def unsupported (e : Explanation F I D) (s : Selection F I) (r : Coins F)
    (T : Table F I n) (y : Vec F I) (a : ℕ) : Prop :=
  a ≤ (agreement T y).card ∧ ¬(e.matchesSelection s ∧ e.identity r y)

lemma large_split (e : Explanation F I D) (s : Selection F I) (r : Coins F)
    (T : Table F I n) (y : Vec F I) (a : ℕ) (h : s.large r T y a) :
    unsupported e s r T y a ∨ e.escape r := by
  by_cases he : e.matchesSelection s ∧ e.identity r y
  · exact Or.inr (e.reduce s he.1 r y h.2 he.2)
  · exact Or.inl ⟨h.1, he⟩

variable (plan : Ω → Schedule F I n t m) (cand : Candidates F I Ω D E)

def residual₀ (a : ℕ) (v : Ω × Coins F) : Prop :=
  let p := plan v.1
  unsupported (cand.parent v.1) p.root v.2 (p.parent v.2) (p.child v.2).message a

def residual₁ (b : ℕ) (v : (Ω × Query n t) × Tape F (Fin t)) : Prop :=
  let (r,γ,s) := v.2
  let p := plan v.1.1
  let Q := v.1.2
  unsupported (cand.child v.1.1 r) (p.child r) s
    (p.finalRows r Q γ s) (p.terminal r Q γ s) b

variable [Fintype Ω] [Nonempty Ω] [Fintype F]

lemma residual_parent (a : ℕ) :
    pr (parentException plan a) ≤
      pr (residual₀ plan cand a) + 5 / (Fintype.card F : ℚ) := by
  let escape := fun v : Ω × Coins F => (cand.parent v.1).escape v.2
  have he : pr escape ≤ 5 / (Fintype.card F : ℚ) :=
    pr_each _ (by positivity) (fun ω => (cand.parent ω).escape_bound)
  refine le_trans (pr_mono ?_) ((pr_union (residual₀ plan cand a) escape).trans
    (add_le_add_right he _))
  rintro ⟨ω,r⟩ h
  exact large_split (cand.parent ω) (plan ω).root r ((plan ω).parent r)
    ((plan ω).child r).message a h

lemma residual_child (ht : t ≤ n) (b : ℕ) :
    pr (childException plan b) ≤
      pr (residual₁ plan cand b) + 5 / (Fintype.card F : ℚ) := by
  haveI := query_nonempty ht
  let escape := fun v : (Ω × Query n t) × Tape F (Fin t) =>
    (cand.child v.1.1 v.2.1).escape v.2.2.2
  have he : pr escape ≤ 5 / (Fintype.card F : ℚ) := by
    apply pr_each _ (by positivity)
    rintro ⟨ω,Q⟩
    apply pr_each _ (by positivity)
    intro r
    apply pr_each _ (by positivity)
    intro γ
    exact (cand.child ω r).escape_bound
  refine le_trans (pr_mono ?_) ((pr_union (residual₁ plan cand b) escape).trans
    (add_le_add_right he _))
  rintro ⟨⟨ω,Q⟩,r,γ,s⟩ h
  exact large_split (cand.child ω r) ((plan ω).child r) s
    ((plan ω).finalRows r Q γ s) ((plan ω).terminal r Q γ s) b h

/-- The only remaining terms concern a common explanation at high
agreement. The two structured scalar checks add 10/q to the earlier
19/q. No independence of the charged events is needed. -/
theorem reduction (ht : t ≤ n) (hu : u ≤ m) (a b : ℕ) :
    pr (failure (u := u) plan) ≤
      pr (residual₀ plan cand a) + pr (residual₁ plan cand b) +
      (sampling n t a + sampling m u b + 29 / (Fintype.card F : ℚ)) := by
  refine (sampled_soundness plan ht hu a b).trans ?_
  refine le_trans (add_le_add_left (add_le_add (residual_parent plan cand a)
    (residual_child plan cand ht b)) _) ?_
  have rearrange : ∀ x y z q : ℚ,
      x + 5/q + (y + 5/q) + (z + 19/q) = x + y + (z + 29/q) := by
    intros
    ring
  exact le_of_eq (rearrange _ _ _ _)

end HinokiOpening
