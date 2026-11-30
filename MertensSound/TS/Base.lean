/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# TS: uniform bounds on the line `Re s = 2` from absolutely convergent Dirichlet series
-/

namespace MertensSound.TS

open Complex

lemma norm_LSeries_le (f : ℕ → ℂ) (s : ℂ) (h : LSeriesSummable f s) :
    ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f (s.re : ℂ) n‖ := by
  unfold LSeries
  refine (norm_tsum_le_tsum_norm h.norm).trans_eq (tsum_congr fun n => ?_)
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, Complex.ofReal_re]

/-- `|ζ'/ζ(s)|` is bounded on `Re s = 2`. -/
theorem exists_logDeriv_bound_two : ∃ B : ℝ, ∀ s : ℂ, s.re = 2 →
    ‖logDeriv riemannZeta s‖ ≤ B := by
  refine ⟨∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
    ((2 : ℝ) : ℂ) n‖, fun s hs2 => ?_⟩
  have hs : 1 < s.re := by rw [hs2]; norm_num
  have h1 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have h2 := norm_LSeries_le _ _ (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  rw [hs2] at h2
  have h3 : logDeriv riemannZeta s
      = -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [logDeriv_apply, h1]
    ring
  rw [h3, norm_neg]
  exact h2

/-- `log |ζ(s)|` is bounded below on `Re s = 2`. -/
theorem exists_log_norm_zeta_lower_two : ∃ B : ℝ, ∀ s : ℂ, s.re = 2 →
    -B ≤ Real.log ‖riemannZeta s‖ := by
  refine ⟨Real.log (∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
    ((2 : ℝ) : ℂ) n‖), fun s hs2 => ?_⟩
  have hs : 1 < s.re := by rw [hs2]; norm_num
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  have h2 := norm_LSeries_le _ _ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  rw [hs2] at h2
  have hz : riemannZeta s ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hm := right_ne_zero_of_mul_eq_one h1
  have h3 : Real.log ‖riemannZeta s‖
      + Real.log ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ = 0 := by
    rw [← Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hm), ← norm_mul, h1, norm_one,
      Real.log_one]
  have h4 := Real.log_le_log (norm_pos_iff.2 hm) h2
  linarith

/-- `log (|t| + 3) ≥ 1`. -/
lemma one_le_log_add_three (t : ℝ) : 1 ≤ Real.log (|t| + 3) := by
  have h0 := abs_nonneg t
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end MertensSound.TS
