/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.L10.Core
import ZetaMoments.PFb.Main
import ZetaMoments.DDa.Main
import ZetaMoments.EFa.Main

/-!
# L10: `LowerLemma` from RH and `TwoSided`
-/

namespace MertensSound.L10

open Complex ZetaMoments ZetaMoments.LZa

lemma final_alg (P D F X a l E C c2 Y : ℝ) (ha : 0 < a) (hc2 : 0 < c2) (hl : c2 ≤ l)
    (hD : D ≤ F + C) (hE : E ≤ 2)
    (H : P - D / l - X * (F / a) / l ^ 2 - E / l ^ 2 ≤ Y) :
    P - (1 + X / (a * l)) * F / l - (|C| / c2 + 2 / c2 ^ 2) ≤ Y := by
  have hl0 : 0 < l := lt_of_lt_of_le hc2 hl
  have hi : 0 < l⁻¹ := inv_pos.2 hl0
  have hic : l⁻¹ ≤ c2⁻¹ := inv_anti₀ hc2 hl
  have hic0 : 0 < c2⁻¹ := inv_pos.2 hc2
  have e1 : (1 + X / (a * l)) * F / l = F * l⁻¹ + X * (F / a) / l ^ 2 := by
    field_simp
  have f1 : D * l⁻¹ ≤ (F + C) * l⁻¹ := mul_le_mul_of_nonneg_right hD hi.le
  have f2 : C * l⁻¹ ≤ |C| * c2⁻¹ :=
    calc C * l⁻¹ ≤ |C| * l⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) hi.le
      _ ≤ |C| * c2⁻¹ := mul_le_mul_of_nonneg_left hic (abs_nonneg C)
  have f3 : E * (l⁻¹ * l⁻¹) ≤ 2 * (c2⁻¹ * c2⁻¹) :=
    mul_le_mul hE (mul_le_mul hic hic hi.le hic0.le) (mul_pos hi hi).le (by norm_num)
  have g1 : D / l = D * l⁻¹ := div_eq_mul_inv _ _
  have g2 : E / l ^ 2 = E * (l⁻¹ * l⁻¹) := by rw [div_eq_mul_inv, sq, mul_inv]
  have g3 : |C| / c2 + 2 / c2 ^ 2 = |C| * c2⁻¹ + 2 * (c2⁻¹ * c2⁻¹) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]
  rw [e1, g3]
  rw [g1, g2] at H
  have f1' : (F + C) * l⁻¹ = F * l⁻¹ + C * l⁻¹ := by ring
  linarith

/-- **(L10)** Lower bound for `log|ζ|` by a short Dirichlet polynomial and the zero sum. -/
theorem lowerLemma (hRH : RiemannHypothesis) (hTS : MertensSound.TwoSided) :
    MertensSound.LowerLemma := by
  have hPF := ZetaMoments.PFb.partialFractions
  have hDD := ZetaMoments.DDa.logDerivDeriv hPF
  have hEF := ZetaMoments.EFa.explicitFormula hPF hDD
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C, hC⟩ := hTS 2
  refine ⟨|C| / Real.log 2 + 2 / Real.log 2 ^ 2, ?_⟩
  intro x σ t hx hσ hσ2 ht hxt
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have ht0 : 0 < |t| := by linarith
  have hζ : riemannZeta (pt t σ) ≠ 0 :=
    riemannZeta_ne_zero_of_half_lt_re hRH (by rw [pt_re]; exact hσ)
  have hts := hC (pt t σ) (by rw [pt_re]; exact hσ.le) (by rw [pt_re]; exact hσ2)
    (by rw [pt_im]; exact ht) hζ
  rw [pt_im] at hts
  have hlogt : 0 ≤ Real.log |t| := Real.log_nonneg ht
  have hD : (logDeriv riemannZeta (pt t σ)).re ≤ zeroSumRe (pt t σ) + C := by
    have := (abs_le.1 hts).2
    linarith
  have H := lowerCore hRH hDD hEF (x := x) ht hx hσ
  -- the error term
  have hE : x ^ (1 - σ) / t ^ 2 + x ^ (0 - σ) ≤ 2 := by
    have htsq : (t ^ 2) ^ ((1 : ℝ) / 2) = |t| := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    have h1 : x ^ (1 - σ) ≤ x ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : x ^ ((1 : ℝ) / 2) ≤ |t| := by
      rw [← htsq]
      exact Real.rpow_le_rpow hx0.le hxt (by norm_num)
    have h3 : |t| ≤ t ^ 2 := by
      rw [← sq_abs t]; nlinarith
    have htpos : 0 < t ^ 2 := by rw [← sq_abs t]; positivity
    have h4 : x ^ (1 - σ) / t ^ 2 ≤ 1 := by
      rw [div_le_one htpos]
      linarith
    have h5 : x ^ (0 - σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    linarith
  exact final_alg _ _ _ _ (σ - 1 / 2) (Real.log x) _ C (Real.log 2) _ (by linarith) hlog2 hlx2
    hD hE H

end MertensSound.L10

#print axioms MertensSound.L10.lowerLemma
