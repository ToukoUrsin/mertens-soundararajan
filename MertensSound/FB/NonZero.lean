/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import ZetaMoments.ZeroBasics
import ZetaMoments.PFb.Main
import ZetaMoments.DDa.Main
import ZetaMoments.OSb.Main
import ZetaMoments.EFa.Main
import MertensSound.FB.Terms

/-!
# FB: the Fejér bound at points where zeta does not vanish (explicit formula + one-sided bound)
-/

namespace MertensSound.FB

open Complex ZetaMoments

/-- The final real-variable step. -/
theorem final_alg (S L Dn lc C₀ S2 l2 : ℝ) (hL : 0 < L) (hl2 : 0 < l2) (hl2L : l2 ≤ L)
    (hS2 : 0 ≤ S2) (h : L ^ 2 / 2 * S ≤ L * Dn + L * (1 / 2 * lc + C₀) + 2 + 2 * S2) :
    S ≤ (lc + (2 * C₀ + (4 + 4 * S2) / l2) + 2 * Dn) / L := by
  rw [le_div_iff₀ hL]
  have h1 : (4 + 4 * S2) / L ≤ (4 + 4 * S2) / l2 :=
    div_le_div_of_nonneg_left (by linarith) hl2 hl2L
  have h2 : S * L ≤ 2 * Dn + lc + 2 * C₀ + (4 + 4 * S2) / L := by
    have e : 2 * Dn + lc + 2 * C₀ + (4 + 4 * S2) / L
        = (L * Dn + L * (1 / 2 * lc + C₀) + 2 + 2 * S2) * 2 / L := by
      field_simp; ring
    rw [e, le_div_iff₀ hL]
    have e2 : S * L * L = 2 * (L ^ 2 / 2 * S) := by ring
    rw [e2]
    linarith
  linarith

/-- The Fejér bound at points of the critical line where zeta does not vanish. -/
theorem fejerBound_of_ne_zero (hRH : RiemannHypothesis) :
    ∃ C : ℝ, ∀ y c : ℝ, 2 ≤ y → 1 ≤ |c| → y ≤ c ^ 2 → riemannZeta (sc c) ≠ 0 →
      ∑' ρ : XiZero, (xiMult ρ : ℝ) * fejer (Real.log y * ((ρ : ℂ).im - c))
        ≤ (Real.log |c| + C + 2 * ‖Dpoly y c‖) / Real.log y := by
  have hPF := ZetaMoments.PFb.partialFractions
  have hDD := ZetaMoments.DDa.logDerivDeriv hPF
  have hEF := ZetaMoments.EFa.explicitFormula hPF hDD
  obtain ⟨C₀, hC₀⟩ := ZetaMoments.OSb.oneSidedBound hPF (1 / 2)
  refine ⟨2 * C₀ + (4 + 4 * S2) / Real.log 2, fun y c hy hc hyc hζ => ?_⟩
  have hy0 : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hL : 0 < Real.log y := Real.log_pos hy1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hs0 : 0 < (sc c).re := by rw [sc_re]; norm_num
  have hs1 : sc c ≠ 1 := sc_ne_one c
  obtain ⟨-, hZ1, hT1, hD⟩ := hDD (sc c) hs0 hs1 hζ
  obtain ⟨hZy, hTy, hE⟩ := hEF y (sc c) hy1.le hs0 hs1 hζ
  have hOS := hC₀ (sc c) (sc_re c).ge (sc_re c).le (by rw [sc_im]; exact hc) hζ
  rw [sc_im] at hOS
  have hF := zeroSumRe_nonneg hRH (s := sc c) (sc_re c).ge
  have hE' := (sum_eq_log_mul_Dpoly hy1 c).symm.trans hE
  rw [hD] at hE'
  -- the zeros
  have hne : ∀ ρ : XiZero, (ρ : ℂ).im ≠ c := by
    intro ρ h
    apply hζ
    have e : sc c = (ρ : ℂ) :=
      Complex.ext (by rw [sc_re, xiZero_re_eq_half hRH ρ]) (by rw [sc_im, h])
    rw [e]
    exact riemannZeta_eq_zero_of_xiZero ρ
  have hZ : (∑' ρ : XiZero, (xiMult ρ : ℂ) / (sc c - (ρ : ℂ)) ^ 2
      - ∑' ρ : XiZero, (xiMult ρ : ℂ) * (y : ℂ) ^ ((ρ : ℂ) - sc c) / ((ρ : ℂ) - sc c) ^ 2).re
      = -(Real.log y ^ 2 / 2)
        * ∑' ρ : XiZero, (xiMult ρ : ℝ) * fejer (Real.log y * ((ρ : ℂ).im - c)) := by
    rw [← hZ1.tsum_sub hZy, Complex.re_tsum (hZ1.sub hZy), ← tsum_mul_left]
    exact tsum_congr fun ρ => zeroTerm_re hRH hy1 c ρ (hne ρ)
  rw [Complex.sub_re] at hZ
  -- real parts
  have hre := congrArg Complex.re hE'
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at hre
  have hQ := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_pole1_le hc))
  have hP := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_pole_le hy0 hc hyc))
  have hT1n := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_triv1_le c))
  have hTyn := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_trivy_le hy1.le c))
  have hDn := abs_le.1 (Complex.abs_re_le_norm (Dpoly y c))
  have hD1 : -(Real.log y * ‖Dpoly y c‖) ≤ Real.log y * (Dpoly y c).re := by
    have := mul_le_mul_of_nonneg_left hDn.1 hL.le
    linarith
  have hld : -(1 / 2 * Real.log |c| + C₀) * Real.log y
      ≤ (logDeriv riemannZeta (sc c)).re * Real.log y :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  refine final_alg _ _ _ _ _ _ _ hL hlog2 hL2 S2_nonneg ?_
  linarith [hQ.1, hQ.2, hP.1, hP.2, hT1n.1, hT1n.2, hTyn.1, hTyn.2]

end MertensSound.FB
