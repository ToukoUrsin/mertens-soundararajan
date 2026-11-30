/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.PE.Mellin

/-!
# PE: `∫_ℝ y^{s+1}/(s(s+1)ζ(s)) dt = 2π ∑_{n ≤ y} μ(n)(y-n)` on `Re s = c > 1`
-/

namespace MertensSound.PE

open Complex MeasureTheory Set

/-- Möbius as a complex sequence. -/
noncomputable def muC (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

lemma sline_re (c t : ℝ) : ((c : ℂ) + t * I).re = c := by simp

lemma zeta_inv_eq {s : ℂ} (hs : 1 < s.re) : (riemannZeta s)⁻¹ = LSeries muC s := by
  have h : riemannZeta s * LSeries muC s = 1 := by
    have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
    exact h
  exact (eq_inv_of_mul_eq_one_right h).symm

lemma norm_term_muC_le (s : ℂ) (n : ℕ) : ‖LSeries.term muC s n‖ ≤ (n : ℝ) ^ (-s.re) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · have hmu : ‖muC n‖ ≤ 1 := by
      unfold muC
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Real.rpow_neg hn0.le, ← one_div]
    gcongr

lemma summable_rpow_neg {c : ℝ} (hc : 1 < c) : Summable (fun n : ℕ => (n : ℝ) ^ (-c)) :=
  Real.summable_nat_rpow.mpr (by linarith)

lemma tsum_rpow_le {c : ℝ} (hc : 1 < c) : ∑' n : ℕ, (n : ℝ) ^ (-c) ≤ 1 + 1 / (c - 1) := by
  have hs := summable_rpow_neg hc
  have hsplit : ∑' n : ℕ, (n : ℝ) ^ (-c)
      = ((0 : ℕ) : ℝ) ^ (-c) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-c) := hs.tsum_eq_zero_add
  have h0 : ((0 : ℕ) : ℝ) ^ (-c) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  have h1 := ZetaAsymptotics.zeta_limit_aux1 hc
  have h2 : 0 ≤ ZetaAsymptotics.termTSum c := tsum_nonneg fun n => ZetaAsymptotics.term_nonneg _ _
  have h3 : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-c) = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ c := by
    refine tsum_congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _), one_div, Nat.cast_add, Nat.cast_one]
  have h4 := mul_nonneg (zero_le_one.trans hc.le) h2
  rw [hsplit, h0, h3, zero_add]
  linarith

lemma norm_zeta_inv_le {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [zeta_inv_eq hs]
  unfold LSeries
  have hsum := summable_rpow_neg hs
  have hn : Summable (fun n => ‖LSeries.term muC s n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_term_muC_le s n) hsum
  calc ‖∑' n, LSeries.term muC s n‖ ≤ ∑' n, ‖LSeries.term muC s n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s.re) := hn.tsum_le_tsum (fun n => norm_term_muC_le s n) hsum
    _ ≤ 1 + 1 / (s.re - 1) := tsum_rpow_le hs

lemma cpow_pos_eq {u : ℝ} (hu : 0 < u) (z : ℂ) :
    (u : ℂ) ^ z = Complex.exp (((Real.log u : ℝ) : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ofReal_log hu.le]

lemma cpow_shift {y a : ℝ} (hy : 0 < y) (ha : 0 < a) (s : ℂ) :
    (y : ℂ) ^ (s + 1) / (a : ℂ) ^ s = y * ((a / y : ℝ) : ℂ) ^ (-s) := by
  have hy' : (y : ℂ) = Complex.exp ((Real.log y : ℝ) : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hy]
  rw [cpow_pos_eq hy, cpow_pos_eq ha, cpow_pos_eq (div_pos ha hy), Real.log_div ha.ne' hy.ne']
  conv_rhs => rw [hy']
  rw [← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The `n`-th term of the Dirichlet series of the integrand. -/
noncomputable def Fterm (c y : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I + 1) * (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹
    * LSeries.term muC ((c : ℂ) + t * I) n

/-- `A_y(t) = y^{s+1}/(s(s+1)ζ(s))` on the line `s = c + it`. -/
noncomputable def Aint (c y t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I + 1) * (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹
    / riemannZeta ((c : ℂ) + t * I)

/-- `M₁(y) = ∑_{n ≤ y} μ(n)(y - n)`. -/
noncomputable def M1 (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (y - n)

lemma integral_Fterm {c y : ℝ} (hc : 0 < c) (hy : 0 < y) {n : ℕ} (hn : n ≠ 0) :
    ∫ t : ℝ, Fterm c y n t = 2 * Real.pi * (muC n * ((max 0 (y - n) : ℝ) : ℂ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpt : ∀ t : ℝ, Fterm c y n t
      = (muC n * y) * ((((n : ℝ) / y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I))
          * (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹) := by
    intro t
    unfold Fterm
    rw [LSeries.term_of_ne_zero hn]
    have h := cpow_shift hy hn0 ((c : ℂ) + t * I)
    rw [ofReal_natCast] at h
    linear_combination (muC n * (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹) * h
  have hy0 : y ≠ 0 := hy.ne'
  have hmax : y * max 0 (1 - (n : ℝ) / y) = max 0 (y - n) := by
    rw [mul_max_of_nonneg _ _ hy.le, mul_zero]
    congr 1
    have h2 : (n : ℝ) / y * y = n := div_mul_cancel₀ _ hy0
    linear_combination -h2
  calc ∫ t : ℝ, Fterm c y n t
      = ∫ t : ℝ, (muC n * y) * ((((n : ℝ) / y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I))
          * (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹) :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = 2 * Real.pi * (muC n * ((max 0 (y - n) : ℝ) : ℂ)) := by
        rw [MeasureTheory.integral_const_mul, perron_kernel hc (div_pos hn0 hy), ← hmax, ofReal_mul]
        ring

lemma norm_Fterm_le {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (n : ℕ) (t : ℝ) :
    ‖Fterm c y n t‖
      ≤ (n : ℝ) ^ (-c) * (y ^ (c + 1) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹) := by
  have h1 := norm_term_muC_le ((c : ℂ) + t * I) n
  rw [sline_re] at h1
  have hk := kern_pos hc t
  have hre1 : ((c : ℂ) + t * I + 1).re = c + 1 := by simp
  have hn : ‖Fterm c y n t‖ = ‖LSeries.term muC ((c : ℂ) + t * I) n‖
      * (y ^ (c + 1) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹) := by
    unfold Fterm
    rw [norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, hre1]
    ring
  rw [hn]
  exact mul_le_mul_of_nonneg_right h1
    (mul_nonneg (Real.rpow_nonneg hy.le _) (inv_nonneg.mpr hk.le))

lemma continuous_sline (c : ℝ) : Continuous fun t : ℝ => (c : ℂ) + t * I := by fun_prop

lemma continuous_ypow {c y : ℝ} (hy : 0 < y) :
    Continuous fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * I + 1) :=
  ((continuous_sline c).add continuous_const).const_cpow (Or.inl (ofReal_ne_zero.mpr hy.ne'))

lemma integrable_Fterm {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (n : ℕ) :
    Integrable (Fterm c y n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : Fterm c y 0 = fun _ => 0 := by
      funext t
      unfold Fterm
      rw [LSeries.term_zero, mul_zero]
    rw [h0]
    exact integrable_zero _ _ _
  · have hcont : Continuous (Fterm c y n) := by
      have h1 : Fterm c y n = fun t : ℝ =>
          (y : ℂ) ^ ((c : ℂ) + t * I + 1) * (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹
            * (muC n / (n : ℂ) ^ ((c : ℂ) + t * I)) := by
        funext t
        unfold Fterm
        rw [LSeries.term_of_ne_zero hn]
      rw [h1]
      have hnp : Continuous fun t : ℝ => (n : ℂ) ^ ((c : ℂ) + t * I) :=
        (continuous_sline c).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))
      exact ((continuous_ypow hy).mul (continuous_kernC hc)).mul
        (continuous_const.div hnp fun t h0 =>
          Nat.cast_ne_zero.mpr hn ((Complex.cpow_eq_zero_iff _ _).mp h0).1)
    refine Integrable.mono'
      (((integrable_kern hc).const_mul (y ^ (c + 1))).const_mul ((n : ℝ) ^ (-c)))
      hcont.aestronglyMeasurable ?_
    filter_upwards with t
    exact norm_Fterm_le hc hy n t

lemma norm_Aint_le {c y : ℝ} (hc : 1 < c) (hy : 0 < y) (t : ℝ) :
    ‖Aint c y t‖
      ≤ y ^ (c + 1) * (1 + 1 / (c - 1)) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹ := by
  have hre : 1 < ((c : ℂ) + t * I).re := by rw [sline_re]; exact hc
  have hz := norm_zeta_inv_le hre
  rw [sline_re] at hz
  have hre1 : ((c : ℂ) + t * I + 1).re = c + 1 := by simp
  have hk := kern_pos (by linarith : 0 < c) t
  have hn : ‖Aint c y t‖ = y ^ (c + 1) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹
      * ‖(riemannZeta ((c : ℂ) + t * I))⁻¹‖ := by
    unfold Aint
    rw [div_eq_mul_inv, norm_mul, norm_mul,
      norm_inv (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hy, hre1]
  rw [hn]
  calc y ^ (c + 1) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹
        * ‖(riemannZeta ((c : ℂ) + t * I))⁻¹‖
      ≤ y ^ (c + 1) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹ * (1 + 1 / (c - 1)) :=
        mul_le_mul_of_nonneg_left hz
          (mul_nonneg (Real.rpow_nonneg hy.le _) (inv_nonneg.mpr hk.le))
    _ = y ^ (c + 1) * (1 + 1 / (c - 1)) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹ := by
        ring

lemma continuous_Aint {c y : ℝ} (hc : 1 < c) (hy : 0 < y) : Continuous (Aint c y) := by
  have hs := continuous_sline c
  have hz : Continuous fun t : ℝ => riemannZeta ((c : ℂ) + t * I) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hne : (c : ℂ) + t * I ≠ 1 := by
      intro h
      have h2 := congrArg Complex.re h
      rw [sline_re, one_re] at h2
      linarith
    exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (c : ℂ) + t * I)
      (differentiableAt_riemannZeta hne).continuousAt hs.continuousAt
  exact ((continuous_ypow hy).mul (continuous_kernC (by linarith : 0 < c))).div hz
    fun t => riemannZeta_ne_zero_of_one_lt_re (by rw [sline_re]; exact hc)

lemma integrable_Aint {c y : ℝ} (hc : 1 < c) (hy : 0 < y) : Integrable (Aint c y) := by
  refine Integrable.mono'
    ((integrable_kern (by linarith : 0 < c)).const_mul (y ^ (c + 1) * (1 + 1 / (c - 1))))
    (continuous_Aint hc hy).aestronglyMeasurable ?_
  filter_upwards with t
  exact norm_Aint_le hc hy t

lemma tsum_Fterm {c y : ℝ} (hc : 1 < c) (t : ℝ) : ∑' n, Fterm c y n t = Aint c y t := by
  have hre : 1 < ((c : ℂ) + t * I).re := by rw [sline_re]; exact hc
  have hL : LSeries muC ((c : ℂ) + t * I) = ∑' n, LSeries.term muC ((c : ℂ) + t * I) n := rfl
  unfold Fterm Aint
  rw [tsum_mul_left, div_eq_mul_inv, zeta_inv_eq hre, hL]

/-- Perron's formula for `M₁`. -/
theorem integral_Aint {c y : ℝ} (hc : 1 < c) (hy : 0 < y) :
    ∫ t : ℝ, Aint c y t = 2 * Real.pi * ((M1 y : ℝ) : ℂ) := by
  have hc0 : 0 < c := by linarith
  have hFint := integrable_Fterm hc0 hy
  have hFsum : Summable fun n : ℕ => ∫ t : ℝ, ‖Fterm c y n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
      ((summable_rpow_neg hc).mul_right
        (∫ t : ℝ, y ^ (c + 1) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹))
    calc ∫ t : ℝ, ‖Fterm c y n t‖
        ≤ ∫ t : ℝ, (n : ℝ) ^ (-c)
            * (y ^ (c + 1) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹) :=
          integral_mono (hFint n).norm
            (((integrable_kern hc0).const_mul (y ^ (c + 1))).const_mul ((n : ℝ) ^ (-c)))
            (fun t => norm_Fterm_le hc0 hy n t)
      _ = (n : ℝ) ^ (-c)
            * ∫ t : ℝ, y ^ (c + 1) * (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹ :=
          MeasureTheory.integral_const_mul _ _
  have hsum1 := hasSum_integral_of_summable_integral_norm hFint hFsum
  have hsum2 : HasSum (fun n : ℕ => ∫ t : ℝ, Fterm c y n t)
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ∫ t : ℝ, Fterm c y n t) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rcases eq_or_ne n 0 with rfl | h0
    · have h0 : Fterm c y 0 = fun _ => 0 := by
        funext t
        unfold Fterm
        rw [LSeries.term_zero, mul_zero]
      rw [h0, integral_zero]
    · have hlt : ⌊y⌋₊ < n := by
        rw [Finset.mem_Icc] at hn
        omega
      have hyn : y < n := Nat.lt_of_floor_lt hlt
      rw [integral_Fterm hc0 hy h0, max_eq_left (by linarith), ofReal_zero, mul_zero, mul_zero]
  have heq := hsum1.unique hsum2
  have hM : ((M1 y : ℝ) : ℂ) = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, muC n * ((y : ℂ) - n) := by
    simp [M1, muC]
  calc ∫ t : ℝ, Aint c y t = ∫ t : ℝ, ∑' n, Fterm c y n t :=
        integral_congr_ae (ae_of_all _ fun t => (tsum_Fterm hc t).symm)
    _ = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ∫ t : ℝ, Fterm c y n t := heq
    _ = 2 * Real.pi * ((M1 y : ℝ) : ℂ) := by
        rw [hM, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        have hn0 : n ≠ 0 := by omega
        have hny : (n : ℝ) ≤ y := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hy.le)
        rw [integral_Fterm hc0 hy hn0, max_eq_right (by linarith), ofReal_sub, ofReal_natCast]

end MertensSound.PE
