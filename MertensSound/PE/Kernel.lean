/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic

/-!
# PE: bounds for the smoothed Perron kernel (KernelBound)
-/

namespace MertensSound.PE

open Complex MeasureTheory

theorem kernelBound_aux : MertensSound.KernelBound := by
  intro x h s hx hh hs
  have hxh : 0 < x + h := by linarith
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have hs1 : s + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hns : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hns1 : 0 < ‖s + 1‖ := norm_pos_iff.mpr hs1
  have hden : ‖(h : ℂ) * s * (s + 1)‖ = h * ‖s‖ * ‖s + 1‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have hint : (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1))
      = (s + 1) * ∫ u in x..(x + h), (u : ℂ) ^ s := by
    rw [integral_cpow (Or.inl (by linarith))]
    field_simp
  have hbound : ‖∫ u in x..(x + h), (u : ℂ) ^ s‖ ≤ (x + h) ^ s.re * h := by
    have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h)
      (f := fun u : ℝ => (u : ℂ) ^ s) (C := (x + h) ^ s.re) (by
        intro u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        exact Real.rpow_le_rpow hu0.le hu.2 hs.le)
    have habs : |x + h - x| = h := by
      rw [add_sub_cancel_left, abs_of_pos hh]
    rw [habs] at key
    exact key
  refine ⟨?_, ?_⟩
  · unfold wker
    rw [norm_div, hden, hint, norm_mul, div_le_div_iff₀ (by positivity) hns]
    calc ‖s + 1‖ * ‖∫ u in x..(x + h), (u : ℂ) ^ s‖ * ‖s‖
        ≤ ‖s + 1‖ * ((x + h) ^ s.re * h) * ‖s‖ := by gcongr
      _ = (x + h) ^ s.re * (h * ‖s‖ * ‖s + 1‖) := by ring
  · unfold wker
    rw [norm_div, hden]
    have hnum : ‖((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖ ≤ 2 * (x + h) ^ (s.re + 1) := by
      calc ‖((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖
          ≤ ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
        _ = (x + h) ^ (s.re + 1) + x ^ (s.re + 1) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hxh, Complex.norm_cpow_eq_rpow_re_of_pos hx]
            simp
        _ ≤ 2 * (x + h) ^ (s.re + 1) := by
            have := Real.rpow_le_rpow hx.le (by linarith : x ≤ x + h)
              (by linarith : 0 ≤ s.re + 1)
            linarith
    gcongr

end MertensSound.PE
