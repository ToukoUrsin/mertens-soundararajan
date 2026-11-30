/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# AT: the range of (T, V) and the real-variable arithmetic of the three exponents
-/

namespace MertensSound.AT

/-- The facts about (T, V) used in the count, for a large parameter K. -/
structure Regime (K T V : ℝ) : Prop where
  hT3 : 3 ≤ T
  hl0 : 0 < Real.log T
  hu1 : 1 ≤ Real.log (Real.log T)
  hVu : Real.log (Real.log T) ≤ V
  hVl : V ≤ Real.log T
  hL : 4 * V ≤ Real.log T
  hK : K ≤ Real.log V
  hKV : K * Real.log V ≤ V
  hq : 2048 * Real.log V ^ 2 ≤ V

lemma regime_aux {K l u V : ℝ} (hK1 : 1 ≤ K) (hlu : Real.exp u = l)
    (hu : Real.exp K + 2 * K + 40000 ≤ u) (hV1 : u ^ 2 ≤ V) (hV2 : V ≤ l / u + 1) :
    u ≤ V ∧ V ≤ l ∧ 4 * V ≤ l ∧ K ≤ Real.log V ∧ K * Real.log V ≤ V ∧
      2048 * Real.log V ^ 2 ≤ V := by
  have hexpK : 0 < Real.exp K := Real.exp_pos K
  have hu4 : 40000 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have huV : u ≤ V := by
    have := mul_le_mul_of_nonneg_left hu4 hu0.le
    nlinarith
  have hV0 : 0 < V := by linarith
  have hl1 : u + 1 ≤ l := by rw [← hlu]; exact Real.add_one_le_exp u
  have hl0 : 0 < l := by linarith
  have hdiv : l / u ≤ l / 40000 := div_le_div_of_nonneg_left hl0.le (by norm_num) hu4
  have h4V : 4 * V ≤ l := by linarith
  have hKlog : K ≤ Real.log V := (Real.le_log_iff_exp_le hV0).mpr (by linarith)
  have hlv0 : 0 ≤ Real.log V := by linarith
  have hs : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV0.le
  have hsu : u ≤ Real.sqrt V := Real.le_sqrt_of_sq_le hV1
  have hs0 : 0 < Real.sqrt V := by linarith
  have hlogs : Real.log (Real.sqrt V) = Real.log V / 2 := Real.log_sqrt hV0.le
  have h1 : Real.log (Real.sqrt V) ≤ Real.sqrt V - 1 := Real.log_le_sub_one_of_pos hs0
  have hr : Real.sqrt (Real.sqrt V) ^ 2 = Real.sqrt V := Real.sq_sqrt hs0.le
  have hr0 : 0 < Real.sqrt (Real.sqrt V) := Real.sqrt_pos.mpr hs0
  have hlogr : Real.log (Real.sqrt (Real.sqrt V)) = Real.log (Real.sqrt V) / 2 :=
    Real.log_sqrt hs0.le
  have h2 : Real.log (Real.sqrt (Real.sqrt V)) ≤ Real.sqrt (Real.sqrt V) - 1 :=
    Real.log_le_sub_one_of_pos hr0
  have hlv2 : Real.log V ≤ 2 * Real.sqrt V := by linarith
  have hlv4 : Real.log V ≤ 4 * Real.sqrt (Real.sqrt V) := by linarith
  refine ⟨huV, by linarith, h4V, hKlog, ?_, ?_⟩
  · have ha : K * Real.log V ≤ K * (2 * Real.sqrt V) :=
      mul_le_mul_of_nonneg_left hlv2 (by linarith)
    have hb : 2 * K * Real.sqrt V ≤ Real.sqrt V * Real.sqrt V :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    nlinarith
  · have ha : Real.log V ^ 2 ≤ (4 * Real.sqrt (Real.sqrt V)) ^ 2 :=
      pow_le_pow_left₀ hlv0 hlv4 2
    have hb : 32768 * Real.sqrt V ≤ Real.sqrt V * Real.sqrt V :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    nlinarith

lemma regime (K : ℝ) (hK1 : 1 ≤ K) : ∃ T₀ : ℝ, ∀ T V : ℝ, T₀ ≤ T →
    Real.log (Real.log T) ^ 2 ≤ V → V ≤ Real.log T / Real.log (Real.log T) + 1 →
    Regime K T V := by
  refine ⟨Real.exp (Real.exp (Real.exp K + 2 * K + 40000)), fun T V hT hV1 hV2 => ?_⟩
  have hexpK : 0 < Real.exp K := Real.exp_pos K
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have hl1 : Real.exp (Real.exp K + 2 * K + 40000) ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT0).mpr hT
  have hl0 : 0 < Real.log T := (Real.exp_pos _).trans_le hl1
  have hu : Real.exp K + 2 * K + 40000 ≤ Real.log (Real.log T) :=
    (Real.le_log_iff_exp_le hl0).mpr hl1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := regime_aux hK1 (Real.exp_log hl0) hu hV1 hV2
  have hl2 : 2 ≤ Real.log T := by
    have := Real.add_one_le_exp (Real.exp K + 2 * K + 40000); linarith
  have hT3 : 3 ≤ T := by
    have h := Real.add_one_le_exp (Real.log T)
    rw [Real.exp_log hT0] at h; linarith
  exact ⟨hT3, hl0, by linarith, h1, h2, h3, h4, h5, h6⟩

/-- Exponent for the soundPoly condition. -/
lemma expo_a {u V : ℝ} (hu : 1 ≤ u) (hV : u ≤ V) :
    (V - 1) * Real.log (u / V) ≤ -(V * Real.log (V / u)) + Real.log V := by
  have hu0 : 0 < u := by linarith
  have hV0 : 0 < V := by linarith
  rw [Real.log_div hu0.ne' hV0.ne', Real.log_div hV0.ne' hu0.ne']
  have h : 0 ≤ Real.log u := Real.log_nonneg hu
  nlinarith

/-- Exponent for the shell condition. -/
lemma expo_b {u V : ℝ} (hu : 1 ≤ u) (hV : 800 ≤ V) :
    (V - 1) * Real.log (800 / V) ≤ -(V * Real.log (V / u)) + 800 * V + Real.log V := by
  have hu0 : 0 < u := by linarith
  have hV0 : 0 < V := by linarith
  rw [Real.log_div (by norm_num) hV0.ne', Real.log_div hV0.ne' hu0.ne']
  have h800 : Real.log 800 ≤ 800 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 800); linarith
  have h800' : 0 ≤ Real.log 800 := Real.log_nonneg (by norm_num)
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  nlinarith [mul_nonneg hV0.le hlu, mul_nonneg hV0.le (sub_nonneg.mpr h800)]

/-- Exponent for the core condition. -/
lemma expo_c {u V : ℝ} (hu : 1 ≤ u) (hV : u ≤ V) (hlv : 1 ≤ Real.log V)
    (hq : 2048 * Real.log V ^ 2 ≤ V) :
    (V / (1 + 1 / Real.log V) - 1) * Real.log (2048 * Real.log V ^ 2 / V)
      ≤ -(V * Real.log (V / u)) + 2 * V * Real.log (Real.log V) + 2049 * V + Real.log V := by
  have hu0 : 0 < u := by linarith
  have hV0 : 0 < V := by linarith
  have hlv0 : 0 < Real.log V := by linarith
  have hllv : 0 ≤ Real.log (Real.log V) := Real.log_nonneg hlv
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have h2048 : Real.log 2048 ≤ 2048 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2048); linarith
  have h2048' : 0 ≤ Real.log 2048 := Real.log_nonneg (by norm_num)
  have hnum : (0 : ℝ) < 2048 * Real.log V ^ 2 := by positivity
  have hlogq : Real.log (2048 * Real.log V ^ 2 / V)
      = Real.log 2048 + 2 * Real.log (Real.log V) - Real.log V := by
    rw [Real.log_div hnum.ne' hV0.ne', Real.log_mul (by norm_num) (pow_pos hlv0 2).ne',
      Real.log_pow]
    push_cast; ring
  have hle : Real.log 2048 + 2 * Real.log (Real.log V) ≤ Real.log V := by
    have h := Real.log_le_log hnum hq
    rw [Real.log_mul (by norm_num) (pow_pos hlv0 2).ne', Real.log_pow] at h
    push_cast at h; linarith
  rw [hlogq, Real.log_div hV0.ne' hu0.ne']
  obtain ⟨lv, hlvd⟩ : ∃ lv, lv = Real.log V := ⟨_, rfl⟩
  obtain ⟨llv, hllvd⟩ : ∃ llv, llv = Real.log (Real.log V) := ⟨_, rfl⟩
  rw [← hllvd] at hllv hle ⊢
  rw [← hlvd] at hlv hlv0 hle ⊢
  obtain ⟨m, hm⟩ : ∃ m, m = lv - 2 * llv - Real.log 2048 := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by linarith
  have hmlv : m ≤ lv := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = V / (1 + 1 / lv) := ⟨_, rfl⟩
  have hden : 0 < 1 + 1 / lv := by positivity
  have hrle : V - V / lv ≤ r := by
    rw [hr, le_div_iff₀ hden]
    have e : (V - V / lv) * (1 + 1 / lv) = V - V / lv ^ 2 := by ring
    have : 0 ≤ V / lv ^ 2 := by positivity
    linarith
  have ha : (V - V / lv) * m ≤ r * m := mul_le_mul_of_nonneg_right hrle hm0
  have hb : V / lv * m ≤ V := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlv0]
    exact mul_le_mul_of_nonneg_left hmlv hV0.le
  have hc : V * m = V * lv - 2 * V * llv - V * Real.log 2048 := by rw [hm]; ring
  have hd : V * Real.log 2048 ≤ 2048 * V := by nlinarith
  have he : 0 ≤ V * Real.log u := mul_nonneg hV0.le hlu
  have hf : (r - 1) * (Real.log 2048 + 2 * llv - lv) = -(r * m) + m := by rw [hm]; ring
  rw [← hr, hf]
  linarith

lemma q_shell {k V L : ℝ} (hV : 0 < V) (hL : 0 < L) (hk : k ≤ V) :
    k * (2 * L ^ 2) / (V * L / 20) ^ 2 ≤ 800 / V := by
  rw [div_le_div_iff₀ (pow_pos (div_pos (mul_pos hV hL) (by norm_num)) 2) hV]
  have h := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg L)) hV.le)
  nlinarith

lemma q_core {k V L lv : ℝ} (hV : 0 < V) (hL : 0 < L) (hlv : 0 < lv) (hk : k ≤ V) :
    k * (8 * L ^ 2) / (V * L / (16 * lv)) ^ 2 ≤ 2048 * lv ^ 2 / V := by
  rw [div_le_div_iff₀ (pow_pos (div_pos (mul_pos hV hL) (by positivity)) 2) hV]
  have hlv' : lv ≠ 0 := hlv.ne'
  have e : 2048 * lv ^ 2 * (V * L / (16 * lv)) ^ 2 = 8 * V ^ 2 * L ^ 2 := by
    field_simp; ring
  rw [e]
  have h := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg L)) hV.le)
  nlinarith

end MertensSound.AT
