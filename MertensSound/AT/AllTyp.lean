/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.AT.Triv

/-!
# AT: every point is typical once V ≥ log T / log log T
-/

namespace MertensSound.AT

open ZetaMoments

lemma exp_quarter_ge {u : ℝ} (hu : 60000 ≤ u) : 24 * u ^ 2 ≤ Real.exp (u / 4) := by
  have h1 : u / 12 + 1 ≤ Real.exp (u / 12) := Real.add_one_le_exp _
  have h2 : Real.exp (u / 4) = Real.exp (u / 12) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : (u / 12) ^ 3 ≤ Real.exp (u / 12) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]

lemma allTyp_num {l u V : ℝ} (hu : 60000 ≤ u) (hl : Real.exp u = l) (hV1 : l / u ≤ V)
    (hV2 : V ≤ l / u + 1) :
    0 < V ∧ 2 ≤ Real.exp (l / V) ∧ 2 ≤ Real.exp ((1 + 1 / Real.log V) * (l / V)) ∧
    2 * Real.sqrt (Real.exp (l / V)) ≤ 2 * V ∧
    2 * Real.sqrt (Real.exp (l / V)) * (l / V) ≤ l / 10 ∧
    2 * Real.sqrt (Real.exp ((1 + 1 / Real.log V) * (l / V))) * ((1 + 1 / Real.log V) * (l / V))
      ≤ l / (8 * Real.log V) := by
  have hu0 : 0 < u := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = Real.exp (u / 4) := ⟨_, rfl⟩
  have hwu : 24 * u ^ 2 ≤ w := by rw [hw]; exact exp_quarter_ge hu
  have hw4 : l = w ^ 4 := by
    rw [← hl, hw, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hw6 : Real.exp (3 * u / 2) = w ^ 6 := by
    rw [hw, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hlogw : Real.log w = u / 4 := by rw [hw, Real.log_exp]
  have hu2 : (60000 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
  have hw1 : 1 ≤ w := by nlinarith
  have hw0 : 0 < w := by linarith
  have hl0 : 0 < l := by rw [hw4]; exact pow_pos hw0 4
  have hww : w ≤ w ^ 2 := le_self_pow₀ hw1 (by norm_num)
  have hww4 : w ≤ w ^ 4 := le_self_pow₀ hw1 (by norm_num)
  have huu : u ≤ u ^ 2 := by nlinarith
  have hw2 : 24 * u ≤ w ^ 2 := by linarith
  have hV1' : l ≤ V * u := by rwa [div_le_iff₀ hu0] at hV1
  have hV1'' : w ^ 4 ≤ V * u := by rw [← hw4]; exact hV1'
  have hV0 : 0 < V := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) hu0.le]
  have hVw : w ^ 2 ≤ V := by
    have h1 : w ^ 2 * u ≤ V * u := by
      nlinarith [mul_le_mul_of_nonneg_left (show u ≤ w ^ 2 by linarith) (sq_nonneg w)]
    exact le_of_mul_le_mul_right h1 hu0
  have hl6 : 60000 ≤ l := by rw [hw4]; nlinarith
  have hVl : 4 * V ≤ l := by
    have h1 : l / u ≤ l / 60000 := div_le_div_of_nonneg_left hl0.le (by norm_num) hu
    linarith
  have hL4 : 4 ≤ l / V := by rw [le_div_iff₀ hV0]; linarith
  have hLu : l / V ≤ u := by rw [div_le_iff₀ hV0]; linarith
  have hlu : Real.log l = u := by rw [← hl, Real.log_exp]
  have hlogV1 : u / 2 ≤ Real.log V := by
    have h := Real.log_le_log (pow_pos hw0 2) hVw
    rw [Real.log_pow, hlogw] at h
    push_cast at h; linarith
  have hlogV2 : Real.log V ≤ u := by
    rw [← hlu]; exact Real.log_le_log hV0 (by linarith)
  have hlv0 : 0 < Real.log V := by linarith
  have hη : 1 / Real.log V ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hη0 : 0 < 1 / Real.log V := one_div_pos.mpr hlv0
  have hL0 : 0 < l / V := by linarith
  have hyL : l / V ≤ (1 + 1 / Real.log V) * (l / V) := by nlinarith [mul_pos hη0 hL0]
  have hyU : (1 + 1 / Real.log V) * (l / V) ≤ 3 * u / 2 := by
    calc (1 + 1 / Real.log V) * (l / V) ≤ (3 / 2) * u :=
          mul_le_mul (by linarith) hLu hL0.le (by norm_num)
      _ = 3 * u / 2 := by ring
  have hx_le : Real.exp (l / V) ≤ w ^ 4 := by
    calc Real.exp (l / V) ≤ Real.exp u := Real.exp_le_exp.mpr hLu
      _ = w ^ 4 := by rw [hl, hw4]
  have hsx : Real.sqrt (Real.exp (l / V)) ≤ w ^ 2 := by
    rw [Real.sqrt_le_left (sq_nonneg w)]
    calc Real.exp (l / V) ≤ w ^ 4 := hx_le
      _ = (w ^ 2) ^ 2 := by ring
  have hy_le : Real.exp ((1 + 1 / Real.log V) * (l / V)) ≤ w ^ 6 := by
    rw [← hw6]; exact Real.exp_le_exp.mpr hyU
  have hsy : Real.sqrt (Real.exp ((1 + 1 / Real.log V) * (l / V))) ≤ w ^ 3 := by
    rw [Real.sqrt_le_left (pow_nonneg hw0.le 3)]
    calc Real.exp ((1 + 1 / Real.log V) * (l / V)) ≤ w ^ 6 := hy_le
      _ = (w ^ 3) ^ 2 := by ring
  have hw3 : 0 < w ^ 3 := pow_pos hw0 3
  refine ⟨hV0, ?_, ?_, ?_, ?_, ?_⟩
  · have := Real.add_one_le_exp (l / V); linarith
  · have := Real.add_one_le_exp ((1 + 1 / Real.log V) * (l / V)); linarith
  · linarith
  · calc 2 * Real.sqrt (Real.exp (l / V)) * (l / V) ≤ 2 * w ^ 2 * u :=
          mul_le_mul (by linarith) hLu hL0.le (by positivity)
      _ ≤ l / 10 := by
          rw [hw4]
          nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg w), mul_nonneg hu0.le (sq_nonneg w)]
  · calc 2 * Real.sqrt (Real.exp ((1 + 1 / Real.log V) * (l / V)))
          * ((1 + 1 / Real.log V) * (l / V))
        ≤ 2 * w ^ 3 * (3 * u / 2) := mul_le_mul (by linarith) hyU (by linarith) (by linarith)
      _ ≤ l / (8 * u) := by
          rw [le_div_iff₀ (by linarith), hw4]
          nlinarith [mul_le_mul_of_nonneg_left hwu hw3.le]
      _ ≤ l / (8 * Real.log V) :=
          div_le_div_of_nonneg_left hl0.le (by linarith) (by linarith)

/-- (AT') Every point is V-typical once V ≥ log T / log log T. -/
theorem allTypical : MertensSound.AllTypical := by
  refine ⟨Real.exp (Real.exp 60000), fun T V t hT hV1 hV2 => ?_⟩
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have hl1 : Real.exp 60000 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hl0 : 0 < Real.log T := (Real.exp_pos _).trans_le hl1
  have hu : 60000 ≤ Real.log (Real.log T) := (Real.le_log_iff_exp_le hl0).mpr hl1
  obtain ⟨hV0, hx2, hy2, hP, hS, hC⟩ := allTyp_num hu (Real.exp_log hl0) hV1 hV2
  have hx2' : 2 ≤ xlen T V := hx2
  have hy2' : 2 ≤ ylen T V := hy2
  have hlogx : Real.log (xlen T V) = Real.log T / V := by unfold xlen; rw [Real.log_exp]
  have hlogy : Real.log (ylen T V) = (1 + 1 / Real.log V) * (Real.log T / V) := by
    unfold ylen; rw [Real.log_exp]
  refine ⟨?_, ?_, ?_⟩
  · have hs : 1 / 2 ≤ ((((1 / 2 + V / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by
      rw [re_add_mul_I]
      have : 0 ≤ V / Real.log T := (div_pos hV0 hl0).le
      linarith
    exact (norm_soundPoly_le_triv hx2' hs).trans hP
  · intro c _
    have h := norm_dpoly_le_triv hx2' c
    rw [hlogx] at h
    exact h.trans hS
  · have h := norm_dpoly_le_triv hy2' t
    rw [hlogy] at h
    exact h.trans hC

end MertensSound.AT
