/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.TS.PFRe
import MertensSound.TS.Base
import MertensSound.TS.TwoSided
import MertensSound.TS.Density
import MertensSound.TS.Lower

/-!
# TS: TwoSided, ZeroDensity, LowerBoundCrude

* `MertensSound.TS.twoSided : MertensSound.TwoSided` (module `MertensSound.TS.TwoSided`, unconditional)
* `MertensSound.TS.zeroDensity : MertensSound.ZeroDensity` (module `MertensSound.TS.Density`, unconditional)
* `MertensSound.TS.lowerBoundCrude (hRH : RiemannHypothesis) : MertensSound.LowerBoundCrude` (below)
-/

namespace MertensSound.TS

open ZetaMoments Complex

theorem lowerBoundCrude (hRH : RiemannHypothesis) : MertensSound.LowerBoundCrude := by
  obtain ⟨K0, hK⟩ := logDeriv_re_eq
  obtain ⟨CZ, hCZ⟩ := zeroDensity
  obtain ⟨B, hB⟩ := exists_log_norm_zeta_lower_two
  have main : ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → t ≠ 0 →
      -((9 / 4 * |CZ| + 2 * |B| + 3 * |K0|) * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)))
        ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ := by
    intro σ t hσ1 hσ2 ht
    obtain ⟨hsum, hD⟩ := hCZ t
    have hD0 : 0 ≤ ∑' ρ : XiZero, (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2) :=
      tsum_nonneg fun ρ => by positivity
    have h1 := log_norm_zeta_ge_aux hRH hK σ t _ hσ1 hσ2 ht
      (fun u hu1 hu2 => zeroSumRe_le_density hRH u t hu1 hu2 hsum)
    have h2 := hB (((2 : ℝ) : ℂ) + (t : ℂ) * I) (by simp)
    have ha : 0 < σ - 1 / 2 := by linarith
    have hLt : 1 ≤ Real.log (|t| + 3) := one_le_log_add_three t
    have hLa1 : Real.log (3 / (σ - 1 / 2)) = Real.log 3 - Real.log (σ - 1 / 2) :=
      Real.log_div (by norm_num) ha.ne'
    have hLa2 : Real.log (3 / 2) - Real.log (σ - 1 / 2) ≤ Real.log (3 / (σ - 1 / 2)) := by
      rw [hLa1]
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 3)
      linarith
    have hLa3 : 0 ≤ Real.log (3 / 2) - Real.log (σ - 1 / 2) :=
      sub_nonneg.2 (Real.log_le_log ha (by linarith))
    have hLa4 : 1 / 2 ≤ Real.log (3 / (σ - 1 / 2)) := by
      have h2' : Real.log 2 ≤ Real.log (3 / (σ - 1 / 2)) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ha]; linarith)
      have := Real.log_two_gt_d9
      linarith
    have hDle : ∑' ρ : XiZero, (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)
        ≤ |CZ| * Real.log (|t| + 3) :=
      hD.trans (mul_le_mul_of_nonneg_right (le_abs_self CZ) (by linarith))
    have hAX := mul_le_mul hDle hLa2 hLa3 (mul_nonneg (abs_nonneg CZ) (by linarith))
    have hLL : 1 / 2 ≤ Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)) := by nlinarith
    have hrest : |B| + 3 / 2 * |K0|
        ≤ (2 * |B| + 3 * |K0|) * (Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2))) := by
      nlinarith [abs_nonneg B, abs_nonneg K0]
    have hB1 := le_abs_self B
    linarith
  refine ⟨9 / 4 * |CZ| + 2 * |B| + 3 * |K0|, fun σ t hσ1 hσ2 hne => ?_⟩
  by_cases ht : t = 0
  · subst ht
    have hz0 : riemannZeta ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) ≠ 0 :=
      riemannZeta_ne_zero_of_half_lt_re hRH (by simpa using hσ1)
    have hc1 : ContinuousAt
        (fun t : ℝ => Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖) 0 := by
      have hin : ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) 0 :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hζ : ContinuousAt riemannZeta ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) :=
        (differentiableAt_riemannZeta hne).continuousAt
      have hcomp : ContinuousAt (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * I)) 0 :=
        ContinuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) (g := riemannZeta) hζ hin
      exact hcomp.norm.log (norm_ne_zero_iff.2 hz0)
    have hc2 : ContinuousAt (fun t : ℝ =>
        -((9 / 4 * |CZ| + 2 * |B| + 3 * |K0|) * Real.log (|t| + 3)
          * Real.log (3 / (σ - 1 / 2)))) 0 := by
      have h3 : abs (0 : ℝ) + 3 ≠ 0 := by rw [abs_zero]; norm_num
      have hl : ContinuousAt (fun t : ℝ => Real.log (abs t + 3)) 0 :=
        (continuous_abs.continuousAt.add continuousAt_const).log h3
      exact ((continuousAt_const.mul hl).mul continuousAt_const).neg
    exact le_of_tendsto_of_tendsto (hc2.tendsto.mono_left nhdsWithin_le_nhds)
      (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := {(0 : ℝ)}ᶜ)
        fun t ht => main σ t hσ1 hσ2 (Set.mem_compl_singleton_iff.1 ht))
  · exact main σ t hσ1 hσ2 ht

end MertensSound.TS

#print axioms MertensSound.TS.twoSided
#print axioms MertensSound.TS.zeroDensity
#print axioms MertensSound.TS.lowerBoundCrude
