/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import ZetaMoments.LZa.Step2

/-!
# L10, core: the mirror of LZa/Step2
`Ψ(u) = Φ(u) + 2 x^{1/2-u} S / log² x + 2 (x^{1-u}/t² + x^{-u}) / log² x` (i.e. LZa's `Φ` with the
error terms added instead of subtracted) is nonincreasing on `[σ₀, ∞)` and tends to `0`.
-/

namespace MertensSound.L10

open Complex Filter Topology ArithmeticFunction ZetaMoments ZetaMoments.LZa

/-- The pole term, for `|t| ≥ 1`. -/
lemma norm_pole_le' {x t u : ℝ} (hx : 0 < x) (ht : 1 ≤ |t|) :
    ‖(x : ℂ) ^ (1 - pt t u) / (1 - pt t u) ^ 2‖ ≤ x ^ (1 - u) / t ^ 2 := by
  have ht0 : 0 < |t| := by linarith
  rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (1 - pt t u).re = 1 - u := by rw [Complex.sub_re, pt_re, Complex.one_re]
  have him : |(1 - pt t u).im| = |t| := by
    rw [Complex.sub_im, pt_im, Complex.one_im, zero_sub, abs_neg]
  have hle : |t| ≤ ‖1 - pt t u‖ := by
    have := Complex.abs_im_le_norm (1 - pt t u)
    rw [him] at this
    exact this
  rw [hre, ← sq_abs t]
  exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hx _).le (pow_pos ht0 2)
    (pow_le_pow_left₀ ht0.le hle 2)

/-- The trivial-zero sum, for `|t| ≥ 1`. -/
lemma norm_trivSum_le' {x t u : ℝ} (hx : 2 ≤ x) (ht : 1 ≤ |t|) :
    ‖∑' k : ℕ, (x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - pt t u) / (2 * ((k : ℂ) + 1) + pt t u) ^ 2‖
      ≤ x ^ (0 - u) := by
  have hx0 : 0 < x := by linarith
  have hsum : HasSum (fun k : ℕ => x ^ (0 - u) * (1 / 2) * ((1 : ℝ) / 2) ^ k) (x ^ (0 - u)) := by
    have h := hasSum_geometric_two.mul_left (x ^ (0 - u) * (1 / 2))
    have e : x ^ (0 - u) * (1 / 2) * 2 = x ^ (0 - u) := by ring
    rw [e] at h
    exact h
  refine tsum_of_norm_bounded hsum fun k => ?_
  have e2 : (2 * ((k : ℂ) + 1)) = (((2 * (k + 1) : ℕ) : ℝ) : ℂ) := by push_cast; ring
  rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx0, e2]
  have hre : (-(((2 * (k + 1) : ℕ) : ℝ) : ℂ) - pt t u).re = (0 - u) + -((2 * (k + 1) : ℕ) : ℝ) := by
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, pt_re]; ring
  have him : |((((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u).im| = |t| := by
    rw [Complex.add_im, Complex.ofReal_im, pt_im, zero_add]
  have hle : 1 ≤ ‖(((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u‖ := by
    have := Complex.abs_im_le_norm ((((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u)
    rw [him] at this
    linarith
  have hden : 1 ≤ ‖(((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u‖ ^ 2 := one_le_pow₀ hle
  rw [hre]
  have hnum : x ^ ((0 - u) + -((2 * (k + 1) : ℕ) : ℝ)) ≤ x ^ (0 - u) * (1 / 2) * ((1 : ℝ) / 2) ^ k := by
    rw [Real.rpow_add hx0, Real.rpow_neg hx0.le ((2 * (k + 1) : ℕ) : ℝ), Real.rpow_natCast,
      mul_assoc (x ^ (0 - u))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hx0 _).le
    have h2 : (2 : ℝ) ^ (k + 1) ≤ x ^ (2 * (k + 1)) := by
      calc (2 : ℝ) ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hx _
        _ ≤ x ^ (2 * (k + 1)) := pow_le_pow_right₀ (by linarith) (by omega)
    have e3 : ((2 : ℝ) ^ (k + 1))⁻¹ = 1 / 2 * ((1 : ℝ) / 2) ^ k := by
      have e4 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      rw [e4, mul_inv, one_div, inv_pow]
    calc (x ^ (2 * (k + 1)))⁻¹ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := inv_anti₀ (by positivity) h2
      _ = 1 / 2 * ((1 : ℝ) / 2) ^ k := e3
  calc x ^ ((0 - u) + -((2 * (k + 1) : ℕ) : ℝ)) / ‖(((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u‖ ^ 2
      ≤ x ^ ((0 - u) + -((2 * (k + 1) : ℕ) : ℝ)) / 1 :=
        div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hx0 _).le one_pos hden
    _ = x ^ ((0 - u) + -((2 * (k + 1) : ℕ) : ℝ)) := div_one _
    _ ≤ x ^ (0 - u) * (1 / 2) * ((1 : ℝ) / 2) ^ k := hnum

lemma re_identity' (G L D Z P E : ℂ) (r : ℝ) (h : G = -L * (r : ℂ) - D - Z + P - E) :
    G.re = -L.re * r - D.re - Z.re + P.re - E.re := by
  subst h
  simp only [Complex.sub_re, Complex.add_re, Complex.re_mul_ofReal, Complex.neg_re]

lemma psi_alg (A Gre Dre Zre Pre Ere X1 X2 X3 S Lx T2 : ℝ) (hL : 0 < Lx) (hT : T2 ≠ 0)
    (hG : Gre = -A * Lx - Dre - Zre + Pre - Ere) (hZ : |Zre| ≤ X1 * S) (hP : |Pre| ≤ X2 / T2)
    (hE : |Ere| ≤ X3) :
    (A - (-Gre / Lx) + Dre / Lx - (-Lx * X1) * S / Lx ^ 2
        - ((-Lx * X2) / T2 + (-Lx * X3)) / Lx ^ 2)
      + 2 * ((-Lx * X1) * S / Lx ^ 2)
      + 2 * (((-Lx * X2) / T2 + (-Lx * X3)) / Lx ^ 2) ≤ 0 := by
  have hLne : Lx ≠ 0 := hL.ne'
  have e : (A - (-Gre / Lx) + Dre / Lx - (-Lx * X1) * S / Lx ^ 2
        - ((-Lx * X2) / T2 + (-Lx * X3)) / Lx ^ 2)
      + 2 * ((-Lx * X1) * S / Lx ^ 2)
      + 2 * (((-Lx * X2) / T2 + (-Lx * X3)) / Lx ^ 2)
      = (-Zre + Pre - Ere - X1 * S - X2 / T2 - X3) / Lx := by
    rw [hG]
    field_simp
    ring
  rw [e]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hL.le
  have h1 := abs_le.1 hZ
  have h2 := abs_le.1 hP
  have h3 := abs_le.1 hE
  linarith [h1.1, h2.2, h3.1]

/-- The auxiliary function `Ψ`. -/
noncomputable def Psi (t x S : ℝ) (u : ℝ) : ℝ :=
  Phi t x S u + 2 * (x ^ (1 / 2 - u) * S / Real.log x ^ 2)
    + 2 * ((x ^ (1 - u) / t ^ 2 + x ^ (0 - u)) / Real.log x ^ 2)

/-- The derivative of `Ψ`. -/
noncomputable def PsiD (t x S : ℝ) (u : ℝ) : ℝ :=
  PhiD t x S u + 2 * ((-(Real.log x) * x ^ (1 / 2 - u)) * S / Real.log x ^ 2)
    + 2 * (((-(Real.log x) * x ^ (1 - u)) / t ^ 2 + (-(Real.log x) * x ^ (0 - u)))
        / Real.log x ^ 2)

lemma hasDerivAt_Psi (hRH : RiemannHypothesis) (hDD : LogDerivDeriv) {t x : ℝ} (S : ℝ)
    (ht0 : t ≠ 0) (hx0 : 0 < x) {u : ℝ} (hu : 1 / 2 < u) :
    HasDerivAt (Psi t x S) (PsiD t x S u) u := by
  have h4 : HasDerivAt (fun v : ℝ => x ^ (1 / 2 - v) * S / Real.log x ^ 2)
      ((-(Real.log x) * x ^ (1 / 2 - u)) * S / Real.log x ^ 2) u :=
    ((hasDerivAt_rpow_const_sub hx0 (1 / 2) u).mul_const S).div_const _
  have h5 : HasDerivAt (fun v : ℝ => (x ^ (1 - v) / t ^ 2 + x ^ (0 - v)) / Real.log x ^ 2)
      (((-(Real.log x) * x ^ (1 - u)) / t ^ 2 + (-(Real.log x) * x ^ (0 - u)))
        / Real.log x ^ 2) u :=
    (((hasDerivAt_rpow_const_sub hx0 1 u).div_const (t ^ 2)).add
      (hasDerivAt_rpow_const_sub hx0 0 u)).div_const _
  have h := ((hasDerivAt_Phi hRH hDD S ht0 hx0 hu).add (h4.const_mul 2)).add (h5.const_mul 2)
  exact h

lemma PsiD_nonpos (hRH : RiemannHypothesis) (hEF : ExplicitFormula) {t x σ₀ u : ℝ}
    (ht : 1 ≤ |t|) (hx : 2 ≤ x) (hσ₀ : 1 / 2 < σ₀) (hu : σ₀ ≤ u) :
    PsiD t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) u ≤ 0 := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h, abs_zero] at ht; linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hζ : riemannZeta (pt t u) ≠ 0 :=
    riemannZeta_ne_zero_of_half_lt_re hRH (by rw [pt_re]; linarith)
  obtain ⟨-, -, heq⟩ := hEF x (pt t u) (by linarith) (by rw [pt_re]; linarith)
    (pt_ne_one ht0 u) hζ
  have hG : (gSum x (pt t u)).re = _ := re_identity' _ _ _ _ _ _ _ heq
  have hZ := (Complex.abs_re_le_norm _).trans (norm_zeroSum_le hRH (t := t) hx0 hσ₀ hu)
  have hP := (Complex.abs_re_le_norm _).trans (norm_pole_le' (u := u) hx0 ht)
  have hE := (Complex.abs_re_le_norm _).trans (norm_trivSum_le' (u := u) hx ht)
  exact psi_alg (logDeriv riemannZeta (pt t u)).re (gSum x (pt t u)).re
    (deriv (logDeriv riemannZeta) (pt t u)).re _ _ _ (x ^ (1 / 2 - u)) (x ^ (1 - u))
    (x ^ (0 - u)) (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) (Real.log x) (t ^ 2) hlx
    (pow_ne_zero 2 ht0) hG hZ hP hE

lemma tendsto_Psi {x : ℝ} (hx1 : 1 < x) (t S : ℝ) : Tendsto (Psi t x S) atTop (𝓝 0) := by
  have e0 : ∀ a b c : ℝ, (0 + 2 * (0 * b / a ^ 2) + 2 * ((0 / c + 0) / a ^ 2) : ℝ) = 0 := by
    intro a b c; simp
  have l4 := (((tendsto_rpow_const_sub hx1 (1 / 2)).mul_const S).div_const
    (Real.log x ^ 2)).const_mul 2
  have l5 := ((((tendsto_rpow_const_sub hx1 1).div_const (t ^ 2)).add
    (tendsto_rpow_const_sub hx1 0)).div_const (Real.log x ^ 2)).const_mul 2
  have h := ((tendsto_Phi hx1 t S).add l4).add l5
  rw [e0] at h
  exact h

/-- The mirror of `ZetaMoments.LZa.step2`: a lower bound for `log|ζ(σ₀+it)|`. -/
theorem lowerCore (hRH : RiemannHypothesis) (hDD : LogDerivDeriv) (hEF : ExplicitFormula)
    {t x σ₀ : ℝ} (ht : 1 ≤ |t|) (hx : 2 ≤ x) (hσ₀ : 1 / 2 < σ₀) :
    (soundPoly x (pt t σ₀)).re
      - (logDeriv riemannZeta (pt t σ₀)).re / Real.log x
      - x ^ (1 / 2 - σ₀) * (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) / Real.log x ^ 2
      - (x ^ (1 - σ₀) / t ^ 2 + x ^ (0 - σ₀)) / Real.log x ^ 2
      ≤ Real.log ‖riemannZeta (pt t σ₀)‖ := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h, abs_zero] at ht; linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hmono : ∀ b : ℝ, σ₀ ≤ b →
      -Psi t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) σ₀
        ≤ -Psi t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) b := fun b hb =>
    le_of_hasDerivAt_nonneg (f := fun u => -Psi t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) u)
      (f' := fun u => -PsiD t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) u) hb
      (fun u hu => (hasDerivAt_Psi hRH hDD _ ht0 hx0 (lt_of_lt_of_le hσ₀ hu.1)).neg)
      (fun u hu => neg_nonneg.2 (PsiD_nonpos hRH hEF ht hx hσ₀ hu.1))
  have hfinal : 0 ≤ Psi t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) σ₀ :=
    le_of_tendsto (tendsto_Psi hx1 t _)
      ((eventually_ge_atTop σ₀).mono fun b hb => neg_le_neg_iff.1 (hmono b hb))
  unfold Psi Phi at hfinal
  linarith [hfinal]

end MertensSound.L10
