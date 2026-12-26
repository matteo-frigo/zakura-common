import HinokiOpening.Algebra

/-! Adaptive sumcheck on lane bits. A prover chooses both coefficients
before the next coin. An entire layer ends with one quotient evaluation. -/

set_option autoImplicit false
noncomputable section
open Classical Finset
namespace HinokiOpening

/-- Outer bits are bound first. Four bits give the sixteen interleaved lanes. -/
def Lanes (I : Type) : ℕ → Type
  | 0 => I
  | n+1 => Bool × Lanes I n

instance laneFinite (I : Type) [Fintype I] : (n : ℕ) → Fintype (Lanes I n)
  | 0 => inferInstanceAs (Fintype I)
  | n+1 =>
    letI := laneFinite I n
    inferInstanceAs (Fintype (Bool × Lanes I n))

/-- A tree of adaptive replies, with the quotient evaluation at the leaf. -/
def Moves (F : Type) : ℕ → Type
  | 0 => F
  | n+1 => Reply F × (F → Moves F n)

abbrev Bits (F : Type) (n : ℕ) := Fin n → F
abbrev Coins (F : Type) := Bits F 4 × F

variable {F I : Type} [Field F]

def step (c : Claim F (Bool × I)) (p : Reply F) (r : F) : Claim F I :=
  ⟨bind c.w r, update c.t p r⟩

/-- Verifier state and the prover's last scalar v, before μ. -/
def play : (n : ℕ) → Claim F (Lanes I n) → Moves F n → Bits F n → Claim F I × F
  | 0, c, p, _ => (c, p)
  | n+1, c, p, r =>
    play n (step c (p : Reply F × (F → Moves F n)).1 (r 0))
      ((p : Reply F × (F → Moves F n)).2 (r 0)) (Fin.tail r)

/-- Analysis only. Bind the actual message at the same points. -/
def folded : (n : ℕ) → Vec F (Lanes I n) → Bits F n → Vec F I
  | 0, m, _ => m
  | n+1, m, r => folded n (bind m (r 0)) (Fin.tail r)

variable [Fintype I] [Fintype F]

lemma step_error (c : Claim F (Bool × I)) (m : Vec F (Bool × I))
    (p : Reply F) (h : ¬c.Holds m) :
    pr (fun r => (step c p r).Holds (bind m r)) ≤ 2 / (Fintype.card F : ℚ) := by
  refine le_trans (pr_mono ?_) (round_error (show c.t ≠ dot c.w m from h) p (honest c.w m))
  intro r hr
  rw [honest_eval]
  exact hr

/-- A false input can reach a true folded claim only through a bad round.
The induction holds for every continuation chosen after the current coin. -/
theorem folds_error (n : ℕ) (c : Claim F (Lanes I n)) (m : Vec F (Lanes I n))
    (p : Moves F n) (h : ¬c.Holds m) :
    pr (fun r => (play n c p r).1.Holds (folded n m r)) ≤
      2 * (n : ℚ) / Fintype.card F := by
  induction n with
  | zero =>
    have hz : ∀ r : Bits F 0, ¬(play 0 c p r).1.Holds (folded 0 m r) := fun _ => h
    rw [pr_none hz]
    simp
  | succ n ih =>
    let a := (p : Reply F × (F → Moves F n)).1
    let next := (p : Reply F × (F → Moves F n)).2
    rw [← pr_equiv (Fin.consEquiv (fun _ : Fin (n+1) => F))]
    refine le_trans (pr_step _ (fun x => (step c a x).Holds (bind m x))
      (e := 2 * (n : ℚ) / Fintype.card F) (by positivity) ?_) ?_
    · intro x hx
      simpa only [Fin.consEquiv, Equiv.coe_fn_mk, play, folded, Fin.cons_zero,
        Fin.tail_cons, a, next] using ih (step c a x) (bind m x) (next x) hx
    · refine le_trans (add_le_add_left (step_error c m a h) _) ?_
      push_cast
      exact le_of_eq (by ring)

/-- The quotient vector is determined before the sumcheck coins.
The prover is free to lie about v after seeing all four of them. -/
def mix (u z : Vec F I) (μ : F) : Vec F I := fun i => μ * u i + z i

def layer (c : Claim F (Lanes I 4)) (p : Moves F 4) (r : Coins F) : Claim F I :=
  let (a,v) := play 4 c p r.1
  ⟨a.w, r.2 * a.t + v⟩

def output (m : Vec F (Lanes I 4)) (z : Vec F I) (r : Coins F) : Vec F I :=
  mix (folded 4 m r.1) z r.2

omit [Fintype F] in
lemma dot_mix (w u z : Vec F I) (μ : F) : dot w (mix u z μ) = μ * dot w u + dot w z := by
  unfold dot mix
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Four quadratic rounds and one fresh affine combination. -/
theorem layer_error (c : Claim F (Lanes I 4)) (m : Vec F (Lanes I 4))
    (z : Vec F I) (p : Moves F 4) (h : ¬c.Holds m) :
    pr (fun r => (layer c p r).Holds (output m z r)) ≤ 9 / (Fintype.card F : ℚ) := by
  refine le_trans (pr_step _
    (fun r => (play 4 c p r).1.Holds (folded 4 m r))
    (e := 1 / (Fintype.card F : ℚ)) (by positivity) ?_) ?_
  · intro r hr
    let a := (play 4 c p r).1
    change a.t ≠ dot a.w (folded 4 m r) at hr
    refine le_trans (pr_mono ?_) (affine_error hr (play 4 c p r).2 (dot a.w z))
    intro μ hμ
    change μ * a.t + (play 4 c p r).2 = dot a.w (mix (folded 4 m r) z μ) at hμ
    rwa [dot_mix] at hμ
  · refine le_trans (add_le_add_left (folds_error 4 c m p h) _) ?_
    norm_num
    exact le_of_eq (by ring)

end HinokiOpening
