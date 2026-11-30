/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.FS.Defs

/-!
# FS: bounds for the Perron kernel wker x (hlen x) s
-/

namespace MertensSound.FS

open Real Complex

theorem hlen_pos {x : ℝ} (hx : 1 < x) : 0 < hlen x := by
  unfold hlen
  have h1 := Real.log_pos hx
  have h2 : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  positivity

theorem hlen_le {x : ℝ} (hx : 0 ≤ x) (h : Real.log x ^ 2 ≤ √x) : hlen x ≤ x := by
  unfold hlen
  calc √x * Real.log x ^ 2 ≤ √x * √x := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)
    _ = x := Real.mul_self_sqrt hx

theorem one_le_hlen {x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ Real.log x) : 1 ≤ hlen x := by
  unfold hlen
  have h1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  have h2 : 1 ≤ Real.log x ^ 2 := one_le_pow₀ hl
  nlinarith

theorem two_x_rpow {x b : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b) :
    (2 * x) ^ b ≤ Real.exp (b * Real.log x + b) := by
  rw [Real.rpow_def_of_pos (by linarith), Real.log_mul (by norm_num) (by linarith)]
  apply Real.exp_le_exp.mpr
  have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hb]

/-- First kernel bound near the critical line: |w(s)| ≤ e² √x e^{a log x} / |s| for
Re s = 1/2 + a, 0 < a ≤ 1. -/
theorem wker_bound1 (hKB : KernelBound) {x a : ℝ} {s : ℂ} (hx : 1 ≤ x) (hh0 : 0 < hlen x)
    (hh : hlen x ≤ x) (ha0 : 0 < a) (ha1 : a ≤ 1) (hs : s.re = 1 / 2 + a) :
    ‖wker x (hlen x) s‖ ≤ Real.exp 2 * √x * Real.exp (a * Real.log x) / ‖s‖ := by
  have hre : 0 < s.re := by rw [hs]; linarith
  have h1 := (hKB x (hlen x) s (by linarith) hh0 hre).1
  have h2 : (x + hlen x) ^ s.re ≤ Real.exp 2 * √x * Real.exp (a * Real.log x) := by
    rw [hs]
    calc (x + hlen x) ^ (1 / 2 + a) ≤ (2 * x) ^ (1 / 2 + a) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ ≤ Real.exp ((1 / 2 + a) * Real.log x + (1 / 2 + a)) := two_x_rpow hx (by linarith)
      _ ≤ Real.exp (2 + Real.log x / 2 + a * Real.log x) := by
          apply Real.exp_le_exp.mpr; nlinarith
      _ = Real.exp 2 * √x * Real.exp (a * Real.log x) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_half, Real.exp_log (by linarith)]
  calc ‖wker x (hlen x) s‖ ≤ (x + hlen x) ^ s.re / ‖s‖ := h1
    _ ≤ Real.exp 2 * √x * Real.exp (a * Real.log x) / ‖s‖ :=
        div_le_div_of_nonneg_right h2 (norm_nonneg s)

/-- Second kernel bound, at height N ≥ x²: |w(u + iN)| ≤ 2e⁴/x². -/
theorem wker_bound2 (hKB : KernelBound) {x u N : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ Real.log x)
    (hh1 : 1 ≤ hlen x) (hh : hlen x ≤ x) (hu0 : 1 / 2 < u) (hu : u ≤ 1 + 1 / Real.log x)
    (hN : x ^ 2 ≤ N) :
    ‖wker x (hlen x) ((u : ℂ) + (N : ℂ) * I)‖ ≤ 2 * Real.exp 4 / x ^ 2 := by
  have hx0 : x ≠ 0 := by linarith
  have hx2 : 0 < x ^ 2 := by positivity
  have hN0 : 0 < N := lt_of_lt_of_le hx2 hN
  have h1 := (hKB x (hlen x) ((u : ℂ) + (N : ℂ) * I) (by linarith) (by linarith)
    (by rw [re_mk]; linarith)).2
  rw [re_mk] at h1
  have hn1 : x ^ 2 ≤ ‖(u : ℂ) + (N : ℂ) * I‖ := by
    have := abs_le_norm_mk u N
    rw [abs_of_pos hN0] at this; linarith
  have hn2 : x ^ 2 ≤ ‖(u : ℂ) + (N : ℂ) * I + 1‖ := by
    have := Complex.abs_im_le_norm ((u : ℂ) + (N : ℂ) * I + 1)
    have him' : ((u : ℂ) + (N : ℂ) * I + 1).im = N := by simp
    rw [him', abs_of_pos hN0] at this; linarith
  have hnum : (x + hlen x) ^ (u + 1) ≤ Real.exp 4 * x ^ 2 := by
    have hinv : 1 / Real.log x ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
    calc (x + hlen x) ^ (u + 1) ≤ (2 * x) ^ (u + 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ ≤ Real.exp ((u + 1) * Real.log x + (u + 1)) := two_x_rpow hx (by linarith)
      _ ≤ Real.exp (4 + 2 * Real.log x) := by
          apply Real.exp_le_exp.mpr
          have h3 : u * Real.log x ≤ (1 + 1 / Real.log x) * Real.log x :=
            mul_le_mul_of_nonneg_right hu (by linarith)
          have h4 : (1 + 1 / Real.log x) * Real.log x = Real.log x + 1 := by
            have : Real.log x ≠ 0 := by linarith
            field_simp
          nlinarith
      _ = Real.exp 4 * x ^ 2 := by
          rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log (by linarith)]; ring
  have hden : 1 * x ^ 2 * x ^ 2 ≤ hlen x * ‖(u : ℂ) + (N : ℂ) * I‖ * ‖(u : ℂ) + (N : ℂ) * I + 1‖ :=
    mul_le_mul (mul_le_mul hh1 hn1 hx2.le (by linarith)) hn2 hx2.le
      (mul_nonneg (by linarith) (norm_nonneg _))
  calc ‖wker x (hlen x) ((u : ℂ) + (N : ℂ) * I)‖
      ≤ 2 * (x + hlen x) ^ (u + 1) /
          (hlen x * ‖(u : ℂ) + (N : ℂ) * I‖ * ‖(u : ℂ) + (N : ℂ) * I + 1‖) := h1
    _ ≤ 2 * (Real.exp 4 * x ^ 2) / (1 * x ^ 2 * x ^ 2) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hden
    _ = 2 * Real.exp 4 / x ^ 2 := by field_simp

end MertensSound.FS
