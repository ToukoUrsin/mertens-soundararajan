/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import ZetaMoments.ZeroBasics
import MertensSound.FB.Fejer

/-!
# FB: the individual terms of the explicit formula on the critical line
-/

namespace MertensSound.FB

open Complex ZetaMoments

/-- The point 1/2 + ic on the critical line. -/
noncomputable def sc (c : ℝ) : ℂ := (1 / 2 : ℂ) + (c : ℂ) * I

theorem half_eq : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num

theorem sc_re (c : ℝ) : (sc c).re = 1 / 2 := by
  rw [sc, half_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem sc_im (c : ℝ) : (sc c).im = c := by
  rw [sc, half_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem sc_ne_one (c : ℝ) : sc c ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [sc_re] at this
  norm_num at this

/-- Real part of the contribution of one zero ρ = 1/2 + iγ, γ ≠ c. -/
theorem zeroTerm_re' {y : ℝ} (hy : 1 < y) (c γ m : ℝ) (hne : γ ≠ c) (ρ : ℂ)
    (hρ : ρ = sc γ) :
    ((m : ℂ) / (sc c - ρ) ^ 2 - (m : ℂ) * (y : ℂ) ^ (ρ - sc c) / (ρ - sc c) ^ 2).re
      = -(Real.log y ^ 2 / 2) * (m * fejer (Real.log y * (γ - c))) := by
  have hy0 : 0 < y := by linarith
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
  have hL : Real.log y ≠ 0 := (Real.log_pos hy).ne'
  have hgc : γ - c ≠ 0 := sub_ne_zero.2 hne
  have h2 : ρ - sc c = ((γ - c : ℝ) : ℂ) * I := by
    rw [hρ, sc, sc]
    push_cast; ring
  have hA : (sc c - ρ) ^ 2 = ((-(γ - c) ^ 2 : ℝ) : ℂ) := by
    have h3 : sc c - ρ = -(((γ - c : ℝ) : ℂ) * I) := by rw [← h2]; ring
    rw [h3, neg_sq, mul_pow, I_sq]
    push_cast; ring
  have hB : (ρ - sc c) ^ 2 = ((-(γ - c) ^ 2 : ℝ) : ℂ) := by
    rw [h2, mul_pow, I_sq]
    push_cast; ring
  have hpow : (y : ℂ) ^ (ρ - sc c)
      = Complex.exp (((Real.log y * (γ - c) : ℝ) : ℂ) * I) := by
    rw [h2, Complex.cpow_def_of_ne_zero hyC, ← Complex.ofReal_log hy0.le]
    congr 1
    push_cast; ring
  have hexpr : (m : ℂ) / (sc c - ρ) ^ 2 - (m : ℂ) * (y : ℂ) ^ (ρ - sc c) / (ρ - sc c) ^ 2
      = ((m / (-(γ - c) ^ 2) : ℝ) : ℂ)
        * (1 - Complex.exp (((Real.log y * (γ - c) : ℝ) : ℂ) * I)) := by
    rw [hA, hB, hpow, Complex.ofReal_div]
    ring
  rw [hexpr, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    fejer_eq (mul_ne_zero hL hgc)]
  field_simp

theorem zeroTerm_re (hRH : RiemannHypothesis) {y : ℝ} (hy : 1 < y) (c : ℝ) (ρ : XiZero)
    (hne : (ρ : ℂ).im ≠ c) :
    ((xiMult ρ : ℂ) / (sc c - (ρ : ℂ)) ^ 2
        - (xiMult ρ : ℂ) * (y : ℂ) ^ ((ρ : ℂ) - sc c) / ((ρ : ℂ) - sc c) ^ 2).re
      = -(Real.log y ^ 2 / 2) * ((xiMult ρ : ℝ) * fejer (Real.log y * ((ρ : ℂ).im - c))) := by
  have hρ : (ρ : ℂ) = sc (ρ : ℂ).im :=
    Complex.ext (by rw [sc_re, xiZero_re_eq_half hRH ρ]) (by rw [sc_im])
  have h := zeroTerm_re' hy c (ρ : ℂ).im (xiMult ρ : ℝ) hne (ρ : ℂ) hρ
  rw [Complex.ofReal_natCast] at h
  exact h

/-- The pole term y^(1-s)/(1-s)². -/
theorem norm_pole_le {y c : ℝ} (hy : 0 < y) (hc : 1 ≤ |c|) (hyc : y ≤ c ^ 2) :
    ‖(y : ℂ) ^ (1 - sc c) / (1 - sc c) ^ 2‖ ≤ 1 := by
  rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : (1 - sc c).re = 1 / 2 := by rw [Complex.sub_re, sc_re, Complex.one_re]; norm_num
  have hle : |c| ≤ ‖1 - sc c‖ := by
    have := Complex.abs_im_le_norm (1 - sc c)
    rwa [Complex.sub_im, sc_im, Complex.one_im, zero_sub, abs_neg] at this
  have hsq : y ^ (1 / 2 : ℝ) ≤ |c| := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hyc
  have hN : 1 ≤ ‖1 - sc c‖ := hc.trans hle
  have h1 : |c| ≤ ‖1 - sc c‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hN)]
  rw [hre]
  exact div_le_one_of_le₀ (hsq.trans h1) (by positivity)

/-- The pole term 1/(s-1)². -/
theorem norm_pole1_le {c : ℝ} (hc : 1 ≤ |c|) : ‖1 / (sc c - 1) ^ 2‖ ≤ 1 := by
  rw [norm_div, norm_one, norm_pow]
  have hle : |c| ≤ ‖sc c - 1‖ := by
    have := Complex.abs_im_le_norm (sc c - 1)
    rwa [Complex.sub_im, sc_im, Complex.one_im, sub_zero] at this
  have hN : 1 ≤ ‖sc c - 1‖ := hc.trans hle
  have h1 : 1 ≤ ‖sc c - 1‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hN)]
  exact div_le_one_of_le₀ h1 (by positivity)

/-- The sum of 1/(k+1)² (any bound for it would do). -/
noncomputable def S2 : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2

theorem summable_S2 : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.congr fun k => ?_
  rw [Nat.cast_add, Nat.cast_one]

theorem S2_nonneg : 0 ≤ S2 := tsum_nonneg fun k => by positivity

theorem triv_norm_ge (k : ℕ) (c : ℝ) : (k : ℝ) + 1 ≤ ‖2 * ((k : ℂ) + 1) + sc c‖ := by
  have h := Complex.re_le_norm (2 * ((k : ℂ) + 1) + sc c)
  have e : 2 * ((k : ℂ) + 1) = ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast; ring
  have hre : (2 * ((k : ℂ) + 1) + sc c).re = 2 * ((k : ℝ) + 1) + 1 / 2 := by
    rw [Complex.add_re, sc_re, e, Complex.ofReal_re]
  rw [hre] at h
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

theorem triv_term_le (k : ℕ) (c : ℝ) :
    1 / ‖2 * ((k : ℂ) + 1) + sc c‖ ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hk.le (triv_norm_ge k c) 2)

theorem norm_triv1_le (c : ℝ) :
    ‖∑' k : ℕ, 1 / (2 * ((k : ℂ) + 1) + sc c) ^ 2‖ ≤ S2 := by
  refine tsum_of_norm_bounded summable_S2.hasSum fun k => ?_
  rw [norm_div, norm_one, norm_pow]
  exact triv_term_le k c

theorem norm_trivy_le {y : ℝ} (hy : 1 ≤ y) (c : ℝ) :
    ‖∑' k : ℕ, (y : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - sc c) / (2 * ((k : ℂ) + 1) + sc c) ^ 2‖
      ≤ S2 := by
  have hy0 : 0 < y := by linarith
  refine tsum_of_norm_bounded summable_S2.hasSum fun k => ?_
  rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
  have hre : (-(2 * ((k : ℂ) + 1)) - sc c).re ≤ 0 := by
    have e : 2 * ((k : ℂ) + 1) = ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast; ring
    have e2 : (-(2 * ((k : ℂ) + 1)) - sc c).re = -(2 * ((k : ℝ) + 1)) - 1 / 2 := by
      rw [Complex.sub_re, sc_re, Complex.neg_re, e, Complex.ofReal_re]
    rw [e2]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h1 : y ^ (-(2 * ((k : ℂ) + 1)) - sc c).re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy hre
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpos : 0 < ‖2 * ((k : ℂ) + 1) + sc c‖ ^ 2 :=
    pow_pos (hk.trans_le (triv_norm_ge k c)) 2
  exact (div_le_div_of_nonneg_right h1 hpos.le).trans (triv_term_le k c)

/-- The Dirichlet polynomial of the explicit formula is log y · D_y(c). -/
theorem sum_eq_log_mul_Dpoly {y : ℝ} (hy : 1 < y) (c : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(sc c)) * (Real.log (y / n) : ℂ)
      = (Real.log y : ℂ) * Dpoly y c := by
  have hy0 : 0 < y := by linarith
  have hL : Real.log y ≠ 0 := (Real.log_pos hy).ne'
  unfold Dpoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hlog : Real.log (y / n) = Real.log y * (1 - Real.log n / Real.log y) := by
    rw [Real.log_div hy0.ne' hn0]
    field_simp
  rw [hlog, Complex.ofReal_mul]
  simp only [sc]
  ring

end MertensSound.FB
