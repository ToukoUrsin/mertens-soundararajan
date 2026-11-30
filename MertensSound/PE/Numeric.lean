/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic

/-!
# PE: elementary numerics for PerronSmooth
-/

namespace MertensSound.PE

lemma final_arith {x r L h Y : ℝ} (hr1 : 1 ≤ r) (hL1 : 1 ≤ L) (hr2 : r * r = x)
    (hh : h = r * L ^ 2) (hY : Y ≤ 14739 * x ^ 2) :
    2 * Y / h * (1 + L) * x⁻¹ ≤ 60000 * (r * L ^ 2) := by
  subst hh
  subst hr2
  have hr0 : 0 < r := by linarith
  have hL0 : 0 < L := by linarith
  have hr0' : r ≠ 0 := hr0.ne'
  have hL0' : L ≠ 0 := hL0.ne'
  have hD : 0 < r * L ^ 2 := by positivity
  have hI : 0 ≤ (r * r)⁻¹ := by positivity
  have s1 : 2 * Y / (r * L ^ 2) ≤ 2 * (14739 * (r * r) ^ 2) / (r * L ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) hD.le
  have s2 : 2 * Y / (r * L ^ 2) * (1 + L) ≤ 2 * (14739 * (r * r) ^ 2) / (r * L ^ 2) * (2 * L) :=
    mul_le_mul s1 (by linarith) (by linarith) (by positivity)
  have hL3 : 1 ≤ L ^ 2 * L := by nlinarith [mul_nonneg hL0.le hL0.le]
  have s3 : r / L ≤ r * L ^ 2 := by
    rw [div_le_iff₀ hL0]
    nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr hL3)]
  calc 2 * Y / (r * L ^ 2) * (1 + L) * (r * r)⁻¹
      ≤ 2 * (14739 * (r * r) ^ 2) / (r * L ^ 2) * (2 * L) * (r * r)⁻¹ :=
        mul_le_mul_of_nonneg_right s2 hI
    _ = 58956 * (r / L) := by
        field_simp
        ring
    _ ≤ 58956 * (r * L ^ 2) := by linarith
    _ ≤ 60000 * (r * L ^ 2) := by nlinarith

lemma numeric {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ Real.log x ∧ 1 ≤ hlen x ∧ 1 < cline x ∧
    0 ≤ 2 * (x + hlen x) ^ (cline x + 1) / hlen x * (1 + 1 / (cline x - 1)) ∧
    2 * (x + hlen x) ^ (cline x + 1) / hlen x * (1 + 1 / (cline x - 1)) * x⁻¹
      ≤ 60000 * (Real.sqrt x * Real.log x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  have hL0 : 0 < Real.log x := by linarith
  have hr1 : 1 ≤ Real.sqrt x := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ x by linarith)
    rwa [Real.sqrt_one] at h
  have hr2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hh : hlen x = Real.sqrt x * Real.log x ^ 2 := rfl
  have hcl : cline x = 1 + 1 / Real.log x := rfl
  have hL2 : 1 ≤ Real.log x ^ 2 := by nlinarith
  have hh1 : 1 ≤ hlen x := by
    rw [hh]
    nlinarith
  have hh0 : 0 < hlen x := by linarith
  have hinv0 : 0 < 1 / Real.log x := by positivity
  have hc : 1 < cline x := by
    rw [hcl]
    linarith
  have hinvL : 1 / Real.log x ≤ 1 := by
    rw [div_le_one hL0]
    exact hL1
  have hZ : 1 + 1 / (cline x - 1) = 1 + Real.log x := by
    rw [hcl, add_sub_cancel_left, one_div_one_div]
  have hq : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hq0 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have hq2 : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hLr : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
    rw [← hq2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq)
      (by linarith : 0 ≤ 4 * x ^ (1 / 4 : ℝ) + Real.log x)]
  have hh16 : hlen x ≤ 16 * x := by
    rw [hh]
    calc Real.sqrt x * Real.log x ^ 2 ≤ Real.sqrt x * (16 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hLr (by linarith)
      _ = 16 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 16 * x := by rw [hr2]
  have hxh0 : 0 < x + hlen x := by linarith
  have hY0 : 0 ≤ (x + hlen x) ^ (cline x + 1) := Real.rpow_nonneg hxh0.le _
  have hexp : cline x + 1 = 2 + 1 / Real.log x := by
    rw [hcl]
    ring
  have hexp3 : cline x + 1 ≤ 3 := by
    rw [hexp]
    linarith
  have hexp0 : 0 ≤ cline x + 1 := by linarith
  have hx1L : x ^ (1 / Real.log x) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx0, mul_one_div_cancel hL0.ne']
  have hxc : x ^ (cline x + 1) ≤ x ^ 2 * 3 := by
    rw [hexp, Real.rpow_add hx0, Real.rpow_two, hx1L]
    exact mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (by positivity)
  have h17 : (17 : ℝ) ^ (cline x + 1) ≤ 4913 := by
    calc (17 : ℝ) ^ (cline x + 1) ≤ (17 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp3
      _ = 4913 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
  have hY : (x + hlen x) ^ (cline x + 1) ≤ 14739 * x ^ 2 := by
    calc (x + hlen x) ^ (cline x + 1) ≤ (17 * x) ^ (cline x + 1) :=
          Real.rpow_le_rpow hxh0.le (by linarith) hexp0
      _ = (17 : ℝ) ^ (cline x + 1) * x ^ (cline x + 1) :=
          Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 4913 * (x ^ 2 * 3) :=
          mul_le_mul h17 hxc (Real.rpow_nonneg hx0.le _) (by norm_num)
      _ = 14739 * x ^ 2 := by ring
  refine ⟨hL1, hh1, hc, ?_, ?_⟩
  · rw [hZ]
    exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hY0) hh0.le) (by linarith)
  · rw [hZ]
    exact final_arith hr1 hL1 hr2 hh hY

lemma final_combine {M A B D p E T : ℝ} (hp : 1 ≤ p) (h1 : p * D = A + B)
    (h2 : |D - M| ≤ E) (h3 : |B| ≤ T) : |M - 1 / p * A| ≤ E + T := by
  have hp0 : 0 < p := by linarith
  have hA : A = p * D - B := by linarith
  have e : M - 1 / p * A = (M - D) + B / p := by
    rw [hA]
    field_simp
    ring
  have hb : |B / p| ≤ T := by
    rw [abs_div, abs_of_pos hp0]
    exact (div_le_self (abs_nonneg B) hp).trans h3
  rw [e]
  rw [abs_le] at h2 hb ⊢
  constructor <;> linarith

end MertensSound.PE
