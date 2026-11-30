/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# TYb: the conditions "T large" used in the proof, and that they hold for `T ≥ T₀`
-/

namespace MertensSound.TYb

/-- The numerical conditions on `(T, V)` used below (`CF`: constant of FejerBound,
`CT`: constant of TwoSided). -/
structure Good (CF CT T V : ℝ) : Prop where
  T1 : 1 ≤ T
  V2 : Real.exp 2 ≤ V
  piV : Real.pi * V ≤ Real.log T
  c3 : Real.log 3 + CF ≤ Real.log T / 200
  c4 : 4 * (Real.log 2 + CF) * Real.log V ≤ Real.log T
  c5 : CT + 1 ≤ Real.log T / 2

theorem exists_good (CF CT : ℝ) : ∃ T₀ : ℝ, ∀ T V : ℝ, T₀ ≤ T →
    Real.log (Real.log T) ^ 2 ≤ V → V ≤ Real.log T / Real.log (Real.log T) + 1 →
    Good CF CT T V := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 200 * (2 + |CF|) + 2 * (|CT| + 1) + 8 := ⟨_, rfl⟩
  refine ⟨Real.exp (Real.exp M), fun T V hT hV1 hV2 => ?_⟩
  have hCF := abs_nonneg CF
  have hCT := abs_nonneg CT
  have hCF' := le_abs_self CF
  have hCT' := le_abs_self CT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hl1 : Real.exp M ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT
  have hl0 : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hl1
  have hlam : M ≤ Real.log (Real.log T) := (Real.le_log_iff_exp_le hl0).2 hl1
  have hlam8 : 8 ≤ Real.log (Real.log T) := by linarith
  have hq := Real.quadratic_le_exp_of_nonneg (x := Real.log (Real.log T)) (by linarith)
  rw [Real.exp_log hl0] at hq
  have hsq : 64 ≤ Real.log (Real.log T) ^ 2 := by nlinarith
  have hV64 : 64 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hdiv : Real.log T / Real.log (Real.log T) ≤ Real.log T / 8 :=
    div_le_div_of_nonneg_left hl0.le (by norm_num) hlam8
  have hVl : V ≤ Real.log T / 8 + 1 := by linarith
  have hl9 : 9 ≤ Real.log T := by nlinarith
  have hπ4 := Real.pi_le_four
  have hVl' : V ≤ Real.log T := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.one_le_exp (Real.exp_pos M).le).trans hT
  · have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hp := Real.exp_pos 1
    nlinarith
  · have := mul_le_mul_of_nonneg_right hπ4 hV0.le
    linarith
  · have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  · have hlogV : Real.log V ≤ Real.log (Real.log T) := Real.log_le_log hV0 hVl'
    have hlogV0 : 0 ≤ Real.log V := Real.log_nonneg (by linarith)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h8 : 8 * (1 + |CF|) ≤ Real.log (Real.log T) := by linarith
    have hp : 0 ≤ (Real.log (Real.log T) - 8 * (1 + |CF|)) * Real.log (Real.log T) :=
      mul_nonneg (sub_nonneg.2 h8) (by linarith)
    calc 4 * (Real.log 2 + CF) * Real.log V
        ≤ 4 * (1 + |CF|) * Real.log V :=
          mul_le_mul_of_nonneg_right (by linarith) hlogV0
      _ ≤ 4 * (1 + |CF|) * Real.log (Real.log T) :=
          mul_le_mul_of_nonneg_left hlogV (by positivity)
      _ ≤ Real.log T := by nlinarith
  · linarith

end MertensSound.TYb
