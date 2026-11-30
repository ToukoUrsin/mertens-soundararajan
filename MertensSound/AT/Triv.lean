/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.Basic
import ZetaMoments.SP.Main
import MertensSound.Basic
import MertensSound.AT.Elem

/-!
# AT: the summand of `Dpoly` and trivial bounds for `soundPoly`, `Dpoly`
-/

namespace MertensSound.AT

open ZetaMoments

/-- The summand of `Dpoly`. -/
noncomputable def dterm (y c : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (c : ℂ) * Complex.I)) *
      ((1 - Real.log n / Real.log y : ℝ) : ℂ)

lemma dpoly_eq (y c : ℝ) : Dpoly y c = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, dterm y c n := rfl

lemma dexp_re (c : ℝ) : (-((1 / 2 : ℂ) + (c : ℂ) * Complex.I)).re = -(1 / 2) := by
  simp

/-- The weight `1 - log n / log y` lies in `[0, 1]` for `1 ≤ n ≤ y`. -/
lemma dweight_mem {y : ℝ} (hy : 2 ≤ y) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊y⌋₊) :
    0 ≤ 1 - Real.log n / Real.log y ∧ 1 - Real.log n / Real.log y ≤ 1 := by
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  have hnx : (n : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp h2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hle : Real.log n ≤ Real.log y := Real.log_le_log (by linarith) hnx
  constructor
  · rw [sub_nonneg, div_le_one hlogy]; exact hle
  · have : 0 ≤ Real.log n / Real.log y := div_nonneg hlogn hlogy.le
    linarith

lemma norm_dterm_le {y : ℝ} (hy : 2 ≤ y) (c : ℝ) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊y⌋₊) :
    ‖dterm y c n‖ ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨hw0, hw1⟩ := dweight_mem hy hn
  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hL0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  unfold dterm
  simp only [norm_mul, Complex.norm_real, Complex.norm_natCast_cpow_of_pos h1, dexp_re,
    Real.norm_of_nonneg hL0, Real.norm_of_nonneg hw0]
  calc ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 / 2) : ℝ)
        * (1 - Real.log n / Real.log y)
      ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 / 2) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hw1 (by positivity)
    _ = _ := mul_one _

/-- Trivial bound `|D_y(c)| ≤ 2 √y log y`. -/
lemma norm_dpoly_le_triv {y : ℝ} (hy : 2 ≤ y) (c : ℝ) :
    ‖Dpoly y c‖ ≤ 2 * Real.sqrt y * Real.log y := by
  rw [dpoly_eq]
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  calc ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, dterm y c n‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖dterm y c n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Real.log y * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        refine (norm_dterm_le hy c hn).trans ?_
        have h1 := Finset.mem_Icc.mp hn
        have hnx : (n : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp h1.2
        have hn0 : (0 : ℝ) < n := by exact_mod_cast h1.1
        have : ArithmeticFunction.vonMangoldt n ≤ Real.log y :=
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn0 hnx)
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = Real.log y * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ Real.log y * (2 * Real.sqrt ⌊y⌋₊) :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_half_le _) hlogy.le
    _ ≤ Real.log y * (2 * Real.sqrt y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (Nat.floor_le (by linarith))) (by norm_num)) hlogy.le
    _ = _ := by ring

/-- Trivial bound `|P_x(s)| ≤ 2 √x`. -/
lemma norm_soundPoly_le_triv {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖soundPoly x s‖ ≤ 2 * Real.sqrt x := by
  have h : soundPoly x s = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, SP.term x s n := rfl
  rw [h]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, SP.term x s n‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖SP.term x s n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ (-(1 / 2) : ℝ) :=
        Finset.sum_le_sum fun n hn => SP.norm_term_le hx hs hn
    _ ≤ 2 * Real.sqrt ⌊x⌋₊ := sum_rpow_neg_half_le _
    _ ≤ 2 * Real.sqrt x :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le (by linarith))) (by norm_num)

end MertensSound.AT
