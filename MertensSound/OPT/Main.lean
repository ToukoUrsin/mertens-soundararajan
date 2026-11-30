/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.OPT.Core

/-!
# OPT: `BlockOpt` (pure real analysis)

With `ℓ = log x`, `M = log ℓ`, `u = log T`, `w = log u`: `√ℓ ≤ u ≤ 3ℓ`, `M/2 ≤ w ≤ 2M`,
`M²/4 ≤ V ≤ u/w + 1`.  If `V ≤ √ℓ M^11` every term of the exponent is `≤ V M`
(`core_small`); otherwise `log V ≥ M/2 + 11 log M` and `u ≥ V M / 4` make the exponent
negative (`core_large`).
-/

namespace MertensSound.OPT

theorem blockOpt : MertensSound.BlockOpt := by
  intro B C₁ C₂
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * |B| + |C₁| + 2 * |C₂| + 20 := ⟨_, rfl⟩
  refine ⟨Real.exp (Real.exp (Real.exp K)), ?_⟩
  intro x T V hx hT1 hT2 hV1 hV2
  have hK20 : 20 ≤ K := by
    have := abs_nonneg B
    have := abs_nonneg C₁
    have := abs_nonneg C₂
    linarith
  have l2a : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have l2b : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- ℓ = log x, M = log ℓ, LM = log M
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hℓ1 : Real.exp (Real.exp K) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hℓ0 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hℓ1
  have hM1 : Real.exp K ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hℓ0).mpr hℓ1
  have hMK : K + 1 ≤ Real.log (Real.log x) := le_trans (Real.add_one_le_exp K) hM1
  have hM0 : 0 < Real.log (Real.log x) := by linarith
  have hLM : K ≤ Real.log (Real.log (Real.log x)) := (Real.le_log_iff_exp_le hM0).mpr hM1
  have hℓM : Real.log (Real.log x) + 1 ≤ Real.log x := by
    have := Real.add_one_le_exp (Real.log (Real.log x))
    rwa [Real.exp_log hℓ0] at this
  -- u = log T
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT1
  have hu1 : Real.sqrt (Real.log x) ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT1
  have hsq0 : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hℓ0
  have hu0 : 0 < Real.log T := lt_of_lt_of_le hsq0 hu1
  have hu2 : Real.log T ≤ 3 * Real.log x := by
    have h1 : Real.log T ≤ Real.log (2 * x ^ 2) := Real.log_le_log hT0 hT2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    linarith
  -- w = log u
  have hw1 : Real.log (Real.log x) / 2 ≤ Real.log (Real.log T) := by
    have := Real.log_le_log hsq0 hu1
    rwa [Real.log_sqrt hℓ0.le] at this
  have hw2 : Real.log (Real.log T) ≤ 2 * Real.log (Real.log x) := by
    have h1 : Real.log (Real.log T) ≤ Real.log (3 * Real.log x) := Real.log_le_log hu0 hu2
    rw [Real.log_mul (by norm_num) hℓ0.ne'] at h1
    have h2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith
  have hw0 : 0 < Real.log (Real.log T) := by linarith
  have hw10 : 10 ≤ Real.log (Real.log T) := by linarith
  -- V
  have hVM : Real.log (Real.log x) ^ 2 / 4 ≤ V := by
    nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ Real.log (Real.log x) / 2) hw1]
  have hV2' : 2 ≤ V := by
    nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 10) hw10]
  have hV0 : 0 < V := by linarith
  have hlw : Real.log (Real.log (Real.log T)) ≤ Real.log 2 + Real.log (Real.log (Real.log x)) := by
    have := Real.log_le_log hw0 hw2
    rwa [Real.log_mul (by norm_num) hM0.ne'] at this
  have ha0 : 0 < Real.log V := Real.log_pos (by linarith)
  have hVu : V ≤ Real.log T + 1 := by
    have : Real.log T / Real.log (Real.log T) ≤ Real.log T := div_le_self hu0.le (by linarith)
    linarith
  have hV1ℓ : V + 1 ≤ Real.log x ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log x - 22) hℓ0.le]
  have ha' : Real.log (V + 1) ≤ 2 * Real.log (Real.log x) := by
    have := Real.log_le_log (by linarith) hV1ℓ
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have ha'0 : 0 < Real.log (V + 1) := Real.log_pos (by linarith)
  have hb' : Real.log (Real.log (V + 1)) ≤ Real.log 2 + Real.log (Real.log (Real.log x)) := by
    have := Real.log_le_log ha'0 ha'
    rwa [Real.log_mul (by norm_num) hM0.ne'] at this
  have hb : Real.log (Real.log V) ≤ Real.log 2 + Real.log (Real.log (Real.log x)) :=
    le_trans (Real.log_le_log ha0 (Real.log_le_log hV0 (by linarith))) hb'
  -- Λ
  have hΛeq : Real.log (Real.log x / Real.log T)
      = Real.log (Real.log x) - Real.log (Real.log T) := Real.log_div hℓ0.ne' hu0.ne'
  have hΛ : max 0 (Real.log (Real.log x / Real.log T)) ≤ Real.log (Real.log x) / 2 :=
    max_le (by linarith) (by rw [hΛeq]; linarith)
  have hq0 : 0 ≤ Real.log 2 + Real.log (Real.log (Real.log x)) := by linarith
  have hqM : Real.log 2 + Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) := by
    have := Real.log_le_sub_one_of_pos hM0
    linarith
  -- the goal
  rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    Real.log_div hV0.ne' hw0.ne']
  rcases le_or_gt V (Real.sqrt (Real.log x) * Real.log (Real.log x) ^ 11) with hcase | hcase
  · exact core_small B C₁ C₂ K _ _ _ V _ _ _ _ _ _ hK hMK hsq0.le hq0 hqM hVM hcase hw0.le hw2
      ha0.le hlw hb hb' hΛ
  · have ha_lb : Real.log (Real.log x) / 2 + 11 * Real.log (Real.log (Real.log x))
        ≤ Real.log V := by
      have := Real.log_le_log (mul_pos hsq0 (pow_pos hM0 11)) hcase.le
      rw [Real.log_mul hsq0.ne' (pow_ne_zero _ hM0.ne'), Real.log_sqrt hℓ0.le, Real.log_pow]
        at this
      push_cast at this
      exact this
    have hu_lb : V * Real.log (Real.log x) / 4 ≤ Real.log T := by
      have h1 : V - 1 ≤ Real.log T / Real.log (Real.log T) := by linarith
      have h2 : (V - 1) * Real.log (Real.log T) ≤ Real.log T := (le_div_iff₀ hw0).mp h1
      have h3 : V / 2 * (Real.log (Real.log x) / 2) ≤ (V - 1) * Real.log (Real.log T) :=
        mul_le_mul (by linarith) hw1 (by linarith) (by linarith)
      linarith
    have hw_lb : Real.log V + Real.log (Real.log (Real.log x)) - 2 * Real.log 2
        ≤ Real.log (Real.log T) := by
      have hVMpos : 0 < V * Real.log (Real.log x) := mul_pos hV0 hM0
      have := Real.log_le_log (by linarith) hu_lb
      rw [Real.log_div hVMpos.ne' (by norm_num), Real.log_mul hV0.ne' hM0.ne',
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
      push_cast at this
      exact this
    have hΛa : max 0 (Real.log (Real.log x / Real.log T)) - Real.log V
        ≤ -(11 * Real.log (Real.log (Real.log x))) + 2 * Real.log 2 := by
      have : max 0 (Real.log (Real.log x / Real.log T))
          ≤ Real.log V - 11 * Real.log (Real.log (Real.log x)) + 2 * Real.log 2 :=
        max_le (by linarith) (by rw [hΛeq]; linarith)
      linarith
    exact core_large B C₁ C₂ K _ _ _ _ V _ _ _ _ _ _ hK hMK hLM l2b l2a hsq0.le hVM hw0.le hw2
      hlw hb hb' hΛ hΛa

end MertensSound.OPT

#print axioms MertensSound.OPT.blockOpt
