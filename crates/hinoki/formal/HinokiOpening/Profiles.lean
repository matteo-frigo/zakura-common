import HinokiOpening.Reduction

/-! Exact arithmetic for the two payment layouts. All comparisons are
kernel-checked using short falling factorials, with no native evaluation. -/

set_option autoImplicit false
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

theorem sample2first : sampling 131072 23 2618 ≤ 1023 / 2^140 := by
  exact sampling_cert 131072 23 2618 1023 (by decide) (by decide +kernel)

theorem sample2last : sampling 32768 17 172 ≤ 971 / 2^140 := by
  exact sampling_cert 32768 17 172 971 (by decide) (by decide +kernel)

theorem sample5first : sampling 262144 21 3600 ≤ 1023 / 2^140 := by
  exact sampling_cert 262144 21 3600 1023 (by decide) (by decide +kernel)

theorem sample5last : sampling 65536 16 243 ≤ 1006 / 2^140 := by
  exact sampling_cert 65536 16 243 1006 (by decide) (by decide +kernel)

variable {F Ω D E : Type} [Field F] [Fintype F] [Fintype Ω] [Nonempty Ω]

/-- Conditional bound for the 2×2 layout, including both draws and all
eleven arithmetic steps. The residue bound is a hypothesis. -/
theorem payment2 (hF : Fintype.card F = 2^256)
    (plan : Ω → Schedule F (Fin 126) 131072 23 32768)
    (cand : Candidates F (Fin 126) Ω D E)
    (hr : pr (residual₀ plan cand 2618) + pr (residual₁ plan cand 172) ≤ 1 / 2^140) :
    pr (failure (u := 17) plan) ≤ 1 / 2^129 := by
  have r := reduction plan cand (by decide : 23 ≤ 131072) (by decide : 17 ≤ 32768) 2618 172
  refine r.trans ((add_le_add hr (add_le_add_left (add_le_add sample2first sample2last) _)).trans ?_)
  rw [hF]
  norm_num

/-- Conditional bound for the 5×5 layout with the same explicit
residual hypothesis. The fingerprint degree and analysis rank can differ. -/
theorem payment5 (hF : Fintype.card F = 2^256)
    (plan : Ω → Schedule F (Fin 201) 262144 21 65536)
    (cand : Candidates F (Fin 201) Ω D E)
    (hr : pr (residual₀ plan cand 3600) + pr (residual₁ plan cand 243) ≤ 1 / 2^140) :
    pr (failure (u := 16) plan) ≤ 1 / 2^129 := by
  have r := reduction plan cand (by decide : 21 ≤ 262144) (by decide : 16 ≤ 65536) 3600 243
  refine r.trans ((add_le_add hr (add_le_add_left (add_le_add sample5first sample5last) _)).trans ?_)
  rw [hF]
  norm_num

end HinokiOpening
