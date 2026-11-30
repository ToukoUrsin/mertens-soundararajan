/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import ZetaMoments.ZeroBasics
import MertensSound.TS.TwoSided
import MertensSound.TS.Base

/-!
# TS2: `∑_ρ m_ρ / (1 + (t-γ)²) ≪ log(|t|+3)` (unconditional)

`m_ρ/(1+(t-γ)²) ≤ 4 m_ρ Re 1/(2+it-ρ)` (only `0 < Re ρ < 1` is used), `F(2+it) ≤ Re ζ'/ζ(2+it)
+ (1/2) log|t| + C` by `twoSided` for `|t| ≥ 1`, and `|ζ'/ζ(2+it)|` is bounded. For `|t| < 1` compare
with `t + 2`.
-/

namespace MertensSound.TS

open ZetaMoments Complex

lemma kernel_le (d v : ℝ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    1 / (1 + v ^ 2) ≤ 4 * (d / (d * d + v * v)) := by
  have hd0 : 0 < d := by linarith
  have hden : 0 < d * d + v * v := by nlinarith [mul_self_nonneg v, mul_pos hd0 hd0]
  rw [show 4 * (d / (d * d + v * v)) = 4 * d / (d * d + v * v) by ring,
    div_le_div_iff₀ (by positivity) hden]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * d - 1) (sq_nonneg v),
    mul_nonneg hd0.le (by linarith : (0 : ℝ) ≤ 4 - d)]

lemma density_term_le (t : ℝ) (ρ : XiZero) :
    (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)
      ≤ 4 * ((xiMult ρ : ℝ) * (1 / ((((2 : ℝ) : ℂ) + (t : ℂ) * I) - (ρ : ℂ))).re) := by
  have h0 := xiZero_re_pos ρ
  have h1 := xiZero_re_lt_one ρ
  have hre : ((((2 : ℝ) : ℂ) + (t : ℂ) * I) - (ρ : ℂ)).re = 2 - (ρ : ℂ).re := by simp
  have him : ((((2 : ℝ) : ℂ) + (t : ℂ) * I) - (ρ : ℂ)).im = t - (ρ : ℂ).im := by simp
  rw [one_div, Complex.inv_re, Complex.normSq_apply, hre, him]
  have hm : (0 : ℝ) ≤ xiMult ρ := Nat.cast_nonneg _
  have key := kernel_le (2 - (ρ : ℂ).re) (t - (ρ : ℂ).im) (by linarith) (by linarith)
  calc (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)
      = (xiMult ρ : ℝ) * (1 / (1 + (t - (ρ : ℂ).im) ^ 2)) := by ring
    _ ≤ (xiMult ρ : ℝ) * (4 * ((2 - (ρ : ℂ).re) / ((2 - (ρ : ℂ).re) * (2 - (ρ : ℂ).re)
          + (t - (ρ : ℂ).im) * (t - (ρ : ℂ).im)))) := mul_le_mul_of_nonneg_left key hm
    _ = _ := by ring

theorem summable_density (t : ℝ) :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
  Summable.of_nonneg_of_le (fun ρ => by positivity) (density_term_le t)
    ((summable_xiMult_mul_inv_sub_re _).mul_left 4)

theorem tsum_density_le (t : ℝ) :
    ∑' ρ : XiZero, (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)
      ≤ 4 * zeroSumRe (((2 : ℝ) : ℂ) + (t : ℂ) * I) := by
  unfold zeroSumRe
  rw [← tsum_mul_left]
  exact (summable_density t).tsum_le_tsum (density_term_le t)
    ((summable_xiMult_mul_inv_sub_re _).mul_left 4)

lemma density_shift (t : ℝ) :
    ∑' ρ : XiZero, (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)
      ≤ 9 * ∑' ρ : XiZero, (xiMult ρ : ℝ) / (1 + (t + 2 - (ρ : ℂ).im) ^ 2) := by
  rw [← tsum_mul_left]
  refine (summable_density t).tsum_le_tsum (fun ρ => ?_) ((summable_density (t + 2)).mul_left 9)
  have hm : (0 : ℝ) ≤ xiMult ρ := Nat.cast_nonneg _
  have hb : 1 + (t + 2 - (ρ : ℂ).im) ^ 2 ≤ 9 * (1 + (t - (ρ : ℂ).im) ^ 2) := by
    nlinarith [sq_nonneg (t - (ρ : ℂ).im), sq_nonneg (2 * (t - (ρ : ℂ).im) - 1)]
  have key : 1 / (1 + (t - (ρ : ℂ).im) ^ 2) ≤ 9 / (1 + (t + 2 - (ρ : ℂ).im) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hb
  calc (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)
      = (xiMult ρ : ℝ) * (1 / (1 + (t - (ρ : ℂ).im) ^ 2)) := by ring
    _ ≤ (xiMult ρ : ℝ) * (9 / (1 + (t + 2 - (ρ : ℂ).im) ^ 2)) :=
        mul_le_mul_of_nonneg_left key hm
    _ = _ := by ring

theorem zeroDensity : MertensSound.ZeroDensity := by
  obtain ⟨C2, hC2⟩ := twoSided 2
  obtain ⟨B, hB⟩ := exists_logDeriv_bound_two
  have hbig : ∀ t : ℝ, 1 ≤ |t| →
      ∑' ρ : XiZero, (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)
        ≤ 4 * (|B| + |C2| + 1 / 2) * Real.log (|t| + 3) := by
    intro t ht
    have hre : (((2 : ℝ) : ℂ) + (t : ℂ) * I).re = 2 := by simp
    have him : (((2 : ℝ) : ℂ) + (t : ℂ) * I).im = t := by simp
    have hz : riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by rw [hre]; norm_num)
    have h1 := hC2 (((2 : ℝ) : ℂ) + (t : ℂ) * I) (by rw [hre]; norm_num) (by rw [hre])
      (by rw [him]; exact ht) hz
    rw [him] at h1
    have h2 := (abs_le.1 h1).1
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hB _ hre))).2
    have h4 := tsum_density_le t
    have hL1 : 1 ≤ Real.log (|t| + 3) := one_le_log_add_three t
    have hL2 : Real.log |t| ≤ Real.log (|t| + 3) := Real.log_le_log (by linarith) (by linarith)
    have hX : |B| + |C2| ≤ (|B| + |C2|) * Real.log (|t| + 3) :=
      le_mul_of_one_le_right (by positivity) hL1
    have hB1 := le_abs_self B
    have hC1 := le_abs_self C2
    linarith
  refine ⟨18 * (4 * (|B| + |C2| + 1 / 2)), fun t => ⟨summable_density t, ?_⟩⟩
  have hL1 := one_le_log_add_three t
  have hC3 : 0 ≤ 4 * (|B| + |C2| + 1 / 2) := by positivity
  by_cases ht : 1 ≤ |t|
  · have h1 := hbig t ht
    have h2 := mul_nonneg hC3 (by linarith : (0 : ℝ) ≤ Real.log (|t| + 3))
    linarith
  · have ht' := abs_lt.1 (not_le.1 ht)
    have hpos : 0 < t + 2 := by linarith [ht'.1]
    have h2 : 1 ≤ |t + 2| := by rw [abs_of_pos hpos]; linarith [ht'.1]
    have h3 := hbig (t + 2) h2
    have h4 := density_shift t
    have h5 : Real.log (|t + 2| + 3) ≤ 2 * Real.log (|t| + 3) := by
      have h6 : |t + 2| + 3 ≤ (|t| + 3) ^ 2 := by
        rw [abs_of_pos hpos]
        nlinarith [le_abs_self t, abs_nonneg t, sq_nonneg |t|]
      calc Real.log (|t + 2| + 3) ≤ Real.log ((|t| + 3) ^ 2) :=
            Real.log_le_log (by positivity) h6
        _ = 2 * Real.log (|t| + 3) := by rw [Real.log_pow]; push_cast; ring
    have h6 := mul_le_mul_of_nonneg_left h5 hC3
    linarith

end MertensSound.TS

#print axioms MertensSound.TS.zeroDensity
