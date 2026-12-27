import HinokiOpening.Estimates

/-! Exact arithmetic for the four payment profiles. All comparisons are
kernel-checked using short falling factorials, with no native evaluation. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
noncomputable section
namespace HinokiOpening

/-- A natural-number certificate avoids unfolding choose at large n. -/
lemma sampling_cert (n t a c : ℕ) (ht : t ≤ n)
    (hc : (a - 1).descFactorial t * 2^140 ≤ c * n.descFactorial t) :
    sampling n t a ≤ (c : ℚ) / 2^140 := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at hc
  have d : (a-1).choose t * 2^140 ≤ c * n.choose t := by
    apply le_of_mul_le_mul_left _ (Nat.factorial_pos t)
    rw [← mul_assoc, mul_left_comm _ c]
    exact hc
  unfold sampling
  have pos : (0 : ℚ) < n.choose t := by exact_mod_cast Nat.choose_pos ht
  rw [div_le_div_iff₀ pos (by positivity)]
  exact_mod_cast d

/-- The two estimates, query counts, and integer sampling budgets at
scale 2^140. The terminal dimension determines both layers. -/
structure Layout where
  first : Estimate
  last : Estimate
  t : ℕ
  u : ℕ
  c : ℕ
  d : ℕ
  data : ℕ

namespace Layout
variable (p : Layout)

/-- Two 4-round sumchecks and two quotient claims. The last rows omit
one lane. A single base-field word completes the trace lift. -/
def views := 1 + 2 * (p.first.d + p.last.d + 18 + p.last.k + 16*p.t + 15*p.u)
def fixed := 16 * p.views + 96 + 32 * (p.t + p.u)

def Valid : Prop :=
  p.first.Valid ∧ p.last.Valid ∧
  p.t ≤ p.first.n ∧ p.u ≤ p.last.n ∧
  (p.first.a-1).descFactorial p.t * 2^140 ≤ p.c * p.first.n.descFactorial p.t ∧
  (p.last.a-1).descFactorial p.u * 2^140 ≤ p.d * p.last.n.descFactorial p.u ∧
  p.c + p.d ≤ 2046 ∧
  p.last.k = (p.data + 3072 + 511) / 512 ∧ p.first.k = 16 * p.last.k ∧
  p.views ≤ 3072

instance : Decidable p.Valid := by unfold Valid; infer_instance

variable {F Ω D E : Type} [Field F] [Fintype F] [Fintype Ω] [Nonempty Ω]

/-- Sharing the sampling budget keeps the two terms together below
2046 / 2^140. One further unit covers the four proposed residual terms.
The final unit more than covers 29 / 2^256. -/
theorem soundness (cert : p.Valid) (hF : Fintype.card F = 2^256)
    (plan : Ω → Schedule F (Fin p.last.k) p.first.n p.t p.last.n)
    (cand : Candidates F (Fin p.last.k) Ω D E)
    (hr : pr (residual₀ plan cand p.first.a) + pr (residual₁ plan cand p.last.a) ≤ 1 / 2^140) :
    pr (failure (u := p.u) plan) ≤ 1 / 2^129 := by
  obtain ⟨_,_,ht,hu,ha,hb,hc,_⟩ := cert
  have hs := add_le_add (sampling_cert _ _ _ _ ht ha) (sampling_cert _ _ _ _ hu hb)
  rw [← add_div, ← Nat.cast_add] at hs
  have h : ((p.c + p.d : ℕ) : ℚ) ≤ 2046 := by exact_mod_cast hc
  have hj := hs.trans (div_le_div_of_nonneg_right h (by positivity))
  have r := reduction plan cand ht hu p.first.a p.last.a
  refine r.trans ((add_le_add hr (add_le_add_left hj _)).trans ?_)
  rw [hF]
  norm_num

/-- Each residual bound is an explicit hypothesis about unsupported
high agreement. Arithmetic alone cannot establish those hypotheses. -/
theorem of_estimates (cert : p.Valid) (hF : Fintype.card F = 2^256)
    (plan : Ω → Schedule F (Fin p.last.k) p.first.n p.t p.last.n)
    (cand : Candidates F (Fin p.last.k) Ω D E)
    (h₀ : pr (residual₀ plan cand p.first.a) ≤ p.first.cost)
    (h₁ : pr (residual₁ plan cand p.last.a) ≤ p.last.cost) :
    pr (failure (u := p.u) plan) ≤ 1 / 2^129 := by
  apply p.soundness cert hF plan cand
  refine (add_le_add (h₀.trans (p.first.bound cert.1))
    (h₁.trans (p.last.bound cert.2.1))).trans ?_
  norm_num

end Layout

def equal2 : Layout := ⟨⟨131072,2032,121,2255,69,2168⟩, ⟨32768,127,11,153,11,147⟩,
  22,17,1906,118,61609⟩
def equal5 : Layout := ⟨⟨262144,3232,199,3649,110,3450⟩, ⟨65536,202,18,235,15,230⟩,
  21,16,1360,577,99985⟩
def expanded2 : Layout := ⟨⟨262144,2032,136,2360,77,2184⟩, ⟨131072,127,13,171,12,149⟩,
  19,14,1748,31,61609⟩
def expanded5 : Layout := ⟨⟨524288,3232,230,3620,126,3482⟩, ⟨262144,202,22,241,17,234⟩,
  18,13,1692,318,99931⟩

theorem cert2 : equal2.Valid ∧ equal2.fixed = 29648 := by decide +kernel
theorem cert5 : equal5.Valid ∧ equal5.fixed = 33712 := by decide +kernel
theorem certExpanded2 : expanded2.Valid ∧ expanded2.fixed = 27024 := by decide +kernel
theorem certExpanded5 : expanded5.Valid ∧ expanded5.fixed = 31664 := by decide +kernel

theorem payment2 {F Ω D E : Type} [Field F] [Fintype F] [Fintype Ω] [Nonempty Ω]
    (hF : Fintype.card F = 2^256)
    (plan : Ω → Schedule F (Fin equal2.last.k) equal2.first.n equal2.t equal2.last.n)
    (cand : Candidates F (Fin equal2.last.k) Ω D E)
    (hr : pr (residual₀ plan cand equal2.first.a) +
      pr (residual₁ plan cand equal2.last.a) ≤ 1 / 2^140) :
    pr (failure (u := equal2.u) plan) ≤ 1 / 2^129 :=
  equal2.soundness cert2.1 hF plan cand hr

theorem payment5 {F Ω D E : Type} [Field F] [Fintype F] [Fintype Ω] [Nonempty Ω]
    (hF : Fintype.card F = 2^256)
    (plan : Ω → Schedule F (Fin equal5.last.k) equal5.first.n equal5.t equal5.last.n)
    (cand : Candidates F (Fin equal5.last.k) Ω D E)
    (hr : pr (residual₀ plan cand equal5.first.a) +
      pr (residual₁ plan cand equal5.last.a) ≤ 1 / 2^140) :
    pr (failure (u := equal5.u) plan) ≤ 1 / 2^129 :=
  equal5.soundness cert5.1 hF plan cand hr

theorem paymentExpanded2 {F Ω D E : Type} [Field F] [Fintype F] [Fintype Ω] [Nonempty Ω]
    (hF : Fintype.card F = 2^256)
    (plan : Ω → Schedule F (Fin expanded2.last.k) expanded2.first.n expanded2.t expanded2.last.n)
    (cand : Candidates F (Fin expanded2.last.k) Ω D E)
    (hr : pr (residual₀ plan cand expanded2.first.a) +
      pr (residual₁ plan cand expanded2.last.a) ≤ 1 / 2^140) :
    pr (failure (u := expanded2.u) plan) ≤ 1 / 2^129 :=
  expanded2.soundness certExpanded2.1 hF plan cand hr

theorem paymentExpanded5 {F Ω D E : Type} [Field F] [Fintype F] [Fintype Ω] [Nonempty Ω]
    (hF : Fintype.card F = 2^256)
    (plan : Ω → Schedule F (Fin expanded5.last.k) expanded5.first.n expanded5.t expanded5.last.n)
    (cand : Candidates F (Fin expanded5.last.k) Ω D E)
    (hr : pr (residual₀ plan cand expanded5.first.a) +
      pr (residual₁ plan cand expanded5.last.a) ≤ 1 / 2^140) :
    pr (failure (u := expanded5.u) plan) ≤ 1 / 2^129 :=
  expanded5.soundness certExpanded5.1 hF plan cand hr

end HinokiOpening
