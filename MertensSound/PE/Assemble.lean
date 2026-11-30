/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.PE.Kernel
import MertensSound.PE.Series

/-!
# PE: assembling the smoothed Perron formula
-/

namespace MertensSound.PE

open Complex MeasureTheory Set

lemma Gker_eq (x h c t : ℝ) :
    Gker x h ((c : ℂ) + t * I) = (Aint c (x + h) t - Aint c x t) / h := by
  unfold Gker wker Aint
  generalize (c : ℂ) + t * I = s
  generalize s + 1 = w
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma conj_cpow_pos {u : ℝ} (hu : 0 < u) (z : ℂ) :
    (starRingEnd ℂ) ((u : ℂ) ^ z) = (u : ℂ) ^ ((starRingEnd ℂ) z) := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hu.le]; exact Real.pi_pos.ne), conj_ofReal]

lemma Gker_conj {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (s : ℂ) :
    Gker x h ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Gker x h s) := by
  have hxh : 0 < x + h := by linarith
  unfold Gker wker
  rw [riemannZeta_conj]
  simp only [map_div₀, map_sub, map_mul, map_add, map_one, conj_ofReal, conj_cpow_pos hxh,
    conj_cpow_pos hx]

theorem perron_half {x h c : ℝ} (hx : 0 < x) (hh : 0 < h) (hc : 1 < c) :
    Integrable (fun t : ℝ => Gker x h ((c : ℂ) + t * I)) ∧
    (∫ t in Ioi (0 : ℝ), Gker x h ((c : ℂ) + t * I)).re
      = Real.pi * ((M1 (x + h) - M1 x) / h) := by
  have hxh : 0 < x + h := by linarith
  have hI1 := integrable_Aint hc hxh
  have hI2 := integrable_Aint hc hx
  have hGint : Integrable (fun t : ℝ => Gker x h ((c : ℂ) + t * I)) := by
    simp_rw [Gker_eq]
    exact (hI1.sub hI2).div_const _
  have htot : ∫ t : ℝ, Gker x h ((c : ℂ) + t * I)
      = 2 * Real.pi * (((M1 (x + h) - M1 x) / h : ℝ) : ℂ) := by
    simp_rw [Gker_eq]
    rw [MeasureTheory.integral_div, MeasureTheory.integral_sub hI1 hI2, integral_Aint hc hxh,
      integral_Aint hc hx]
    push_cast
    ring
  have hneg : ∀ t : ℝ, Gker x h ((c : ℂ) + ((-t : ℝ) : ℂ) * I)
      = (starRingEnd ℂ) (Gker x h ((c : ℂ) + t * I)) := by
    intro t
    rw [← Gker_conj hx hh]
    congr 1
    rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, ofReal_neg]
    ring
  have hIic : ∫ t in Iic (0 : ℝ), Gker x h ((c : ℂ) + t * I)
      = (starRingEnd ℂ) (∫ t in Ioi (0 : ℝ), Gker x h ((c : ℂ) + t * I)) := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ => Gker x h ((c : ℂ) + t * I))
    rw [neg_zero] at h1
    calc ∫ t in Iic (0 : ℝ), Gker x h ((c : ℂ) + t * I)
        = ∫ t in Ioi (0 : ℝ), Gker x h ((c : ℂ) + ((-t : ℝ) : ℂ) * I) := h1.symm
      _ = ∫ t in Ioi (0 : ℝ), (starRingEnd ℂ) (Gker x h ((c : ℂ) + t * I)) :=
          setIntegral_congr_fun measurableSet_Ioi (fun t _ => hneg t)
      _ = (starRingEnd ℂ) (∫ t in Ioi (0 : ℝ), Gker x h ((c : ℂ) + t * I)) := integral_conj
  have hsum : (∫ t in Iic (0 : ℝ), Gker x h ((c : ℂ) + t * I))
      + (∫ t in Ioi (0 : ℝ), Gker x h ((c : ℂ) + t * I))
      = ∫ t : ℝ, Gker x h ((c : ℂ) + t * I) :=
    intervalIntegral.integral_Iic_add_Ioi hGint.integrableOn hGint.integrableOn
  refine ⟨hGint, ?_⟩
  have hre := congrArg Complex.re hsum
  rw [hIic, htot, add_re, conj_re] at hre
  have e : (2 * (Real.pi : ℂ) * (((M1 (x + h) - M1 x) / h : ℝ) : ℂ))
      = ((2 * Real.pi * ((M1 (x + h) - M1 x) / h) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, ofReal_re] at hre
  linarith

theorem tail_bound {x h c T : ℝ} (hx : 0 < x) (hh : 0 < h) (hc : 1 < c) (hT : 0 < T) :
    ‖∫ t in Ioi T, Gker x h ((c : ℂ) + t * I)‖
      ≤ 2 * (x + h) ^ (c + 1) / h * (1 + 1 / (c - 1)) * T⁻¹ := by
  have hc0 : 0 < c := by linarith
  have hP : 0 ≤ 2 * (x + h) ^ (c + 1) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith) _)
  have hpt : ∀ t ∈ Ioi T, ‖Gker x h ((c : ℂ) + t * I)‖
      ≤ 2 * (x + h) ^ (c + 1) / h * (1 + 1 / (c - 1)) * t ^ (-2 : ℝ) := by
    intro t ht
    have ht0 : 0 < t := hT.trans ht
    have hre : ((c : ℂ) + t * I).re = c := sline_re c t
    have hk := (kernelBound_aux x h ((c : ℂ) + t * I) hx hh (by rw [hre]; exact hc0)).2
    rw [hre] at hk
    have hz := norm_zeta_inv_le (s := (c : ℂ) + t * I) (by rw [hre]; exact hc)
    rw [hre] at hz
    have hlow := (norm_lower hc0 t).2
    have ht2 : 0 < t ^ 2 := by positivity
    have e0 : h * t ^ 2 ≤ h * ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlow hh.le
    have e1 : 2 * (x + h) ^ (c + 1) / (h * ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)
        ≤ 2 * (x + h) ^ (c + 1) / (h * t ^ 2) :=
      div_le_div_of_nonneg_left hP (mul_pos hh ht2) e0
    have e2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [Real.rpow_neg ht0.le, Real.rpow_two]
    unfold Gker
    rw [div_eq_mul_inv, norm_mul]
    calc ‖wker x h ((c : ℂ) + t * I)‖ * ‖(riemannZeta ((c : ℂ) + t * I))⁻¹‖
        ≤ 2 * (x + h) ^ (c + 1) / (h * t ^ 2) * (1 + 1 / (c - 1)) :=
          mul_le_mul (hk.trans e1) hz (norm_nonneg _) (div_nonneg hP (mul_pos hh ht2).le)
      _ = 2 * (x + h) ^ (c + 1) / h * (1 + 1 / (c - 1)) * t ^ (-2 : ℝ) := by
          rw [e2]
          ring
  have hGn : IntegrableOn (fun t : ℝ => ‖Gker x h ((c : ℂ) + t * I)‖) (Ioi T) :=
    (perron_half hx hh hc).1.norm.integrableOn
  have hint : IntegrableOn
      (fun t : ℝ => 2 * (x + h) ^ (c + 1) / h * (1 + 1 / (c - 1)) * t ^ (-2 : ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul _
  have hval : -T ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = T⁻¹ := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  calc ‖∫ t in Ioi T, Gker x h ((c : ℂ) + t * I)‖
      ≤ ∫ t in Ioi T, ‖Gker x h ((c : ℂ) + t * I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi T, 2 * (x + h) ^ (c + 1) / h * (1 + 1 / (c - 1)) * t ^ (-2 : ℝ) :=
        setIntegral_mono_on hGn hint measurableSet_Ioi hpt
    _ = 2 * (x + h) ^ (c + 1) / h * (1 + 1 / (c - 1)) * T⁻¹ := by
        rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT, hval]

lemma M1_diff {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    |(M1 (x + h) - M1 x) / h - mertens x| ≤ h + 1 := by
  have hab : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have hIcc : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by
    ext k
    rw [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hM1a : M1 (x + h) = ∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n) := by
    unfold M1
    rw [hIcc]
  have hM1b : M1 x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n) := by
    unfold M1
    rw [hIcc]
  have hM : mertens x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
    unfold mertens
    rw [hIcc]
  have h1 : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)
      + ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)
      = ∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n) :=
    Finset.sum_Ioc_consecutive
      (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)) (Nat.zero_le ⌊x⌋₊) hab
  have h2 : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)
      - ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n)
      = h * ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hbound : |∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)| ≤ (h + 1) * h := by
    calc |∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)|
        ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
            |((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, h := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Ioc] at hn
          have hxn : x < n := Nat.lt_of_floor_lt hn.1
          have hnx : (n : ℝ) ≤ x + h :=
            (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
          have hmu : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          have habs : |x + h - n| ≤ h := by
            rw [abs_le]
            constructor <;> linarith
          rw [abs_mul]
          calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * |x + h - n|
              ≤ 1 * h := mul_le_mul hmu habs (abs_nonneg _) zero_le_one
            _ = h := one_mul h
      _ = ((⌊x + h⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) * h := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (h + 1) * h := by
          refine mul_le_mul_of_nonneg_right ?_ hh.le
          rw [Nat.cast_sub hab]
          have e1 := Nat.floor_le (by linarith : 0 ≤ x + h)
          have e2 := Nat.lt_floor_add_one x
          linarith
  have E : M1 (x + h) - M1 x = h * mertens x + ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n) := by
    rw [hM1a, hM1b, hM]
    linarith
  have e : (M1 (x + h) - M1 x) / h - mertens x = (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)) / h := by
    rw [E]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact hbound

end MertensSound.PE
