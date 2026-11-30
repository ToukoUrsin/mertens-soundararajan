/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# PE: the Perron kernel integral `(1/2π) ∫ u^{-s}/(s(s+1)) dt = (1-u)^+` via Mellin inversion
-/

namespace MertensSound.PE

open Complex MeasureTheory Set

lemma sline_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma sline_add_one_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma norm_lower {c : ℝ} (hc : 0 < c) (t : ℝ) :
    min c 1 / 2 * (1 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ ∧
    t ^ 2 ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
  have hre : ((c : ℂ) + t * I).re = c := by simp
  have him : ((c : ℂ) + t * I).im = t := by simp
  have hre1 : ((c : ℂ) + t * I + 1).re = c + 1 := by simp
  have him1 : ((c : ℂ) + t * I + 1).im = t := by simp
  have ha1 : c ≤ ‖(c : ℂ) + t * I‖ := by
    have := Complex.abs_re_le_norm ((c : ℂ) + t * I)
    rw [hre] at this
    exact (le_abs_self c).trans this
  have ha2 : |t| ≤ ‖(c : ℂ) + t * I‖ := by
    have := Complex.abs_im_le_norm ((c : ℂ) + t * I)
    rwa [him] at this
  have hb1 : 1 ≤ ‖(c : ℂ) + t * I + 1‖ := by
    have := Complex.abs_re_le_norm ((c : ℂ) + t * I + 1)
    rw [hre1] at this
    have h2 := le_abs_self (c + 1)
    linarith
  have hb2 : |t| ≤ ‖(c : ℂ) + t * I + 1‖ := by
    have := Complex.abs_im_le_norm ((c : ℂ) + t * I + 1)
    rwa [him1] at this
  have h1 : c ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by nlinarith
  have h2 : t ^ 2 ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  refine ⟨?_, h2⟩
  have hm1 := min_le_left c 1
  have hm2 := min_le_right c 1
  have hm0 := lt_min hc one_pos
  nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.mpr hm2) (sq_nonneg t)]

lemma kern_pos {c : ℝ} (hc : 0 < c) (t : ℝ) :
    0 < ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ :=
  mul_pos (norm_pos_iff.mpr (sline_ne_zero hc t)) (norm_pos_iff.mpr (sline_add_one_ne_zero hc t))

lemma integrable_kern {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖)⁻¹) := by
  have hm : 0 < min c 1 / 2 := by
    have := lt_min hc one_pos
    linarith
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (min c 1 / 2)⁻¹) ?_ ?_
  · have h1 : Continuous fun t : ℝ => (c : ℂ) + t * I := by fun_prop
    have h2 : Continuous fun t : ℝ => (c : ℂ) + t * I + 1 := by fun_prop
    exact ((h1.norm.mul h2.norm).inv₀ fun t => (kern_pos hc t).ne').aestronglyMeasurable
  · filter_upwards with t
    have h := (norm_lower hc t).1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (kern_pos hc t).le), ← mul_inv]
    exact inv_anti₀ (by positivity) h

lemma continuous_kernC {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹) := by
  apply Continuous.inv₀ (by fun_prop)
  intro t
  exact mul_ne_zero (sline_ne_zero hc t) (sline_add_one_ne_zero hc t)

lemma integrable_kernC {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹) := by
  refine (integrable_kern hc).mono' (continuous_kernC hc).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_inv, norm_mul]

/-- The hat function `(1-u)^+` on `u > 0`, written with indicators. -/
noncomputable def hat (u : ℝ) : ℂ :=
  indicator (Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)) u
    - indicator (Ioc (0 : ℝ) 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u

lemma hat_of_pos {u : ℝ} (hu : 0 < u) : hat u = ((max 0 (1 - u) : ℝ) : ℂ) := by
  unfold hat
  by_cases h1 : u ≤ 1
  · have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, h1⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, max_eq_right (by linarith)]
    simp
  · have hm : u ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_left (by linarith)]
    simp

lemma hasMellin_hat {s : ℂ} (hs : 0 < s.re) : HasMellin hat s (1 / s - 1 / (s + 1)) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
  have h3 := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h3
  exact h3

lemma continuousAt_hat {x : ℝ} (hx : 0 < x) : ContinuousAt hat x := by
  have hc : ContinuousAt (fun u : ℝ => ((max 0 (1 - u) : ℝ) : ℂ)) x :=
    (continuous_ofReal.comp (continuous_const.max (continuous_const.sub continuous_id))).continuousAt
  refine hc.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with u hu
  exact (hat_of_pos hu).symm

/-- Perron's formula for the kernel `1/(s(s+1))`. -/
theorem perron_kernel {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ∫ t : ℝ, (u : ℂ) ^ (-((c : ℂ) + t * I)) * (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹
      = 2 * Real.pi * ((max 0 (1 - u) : ℝ) : ℂ) := by
  have hmel : ∀ t : ℝ, mellin hat ((c : ℂ) + t * I)
      = (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))⁻¹ := by
    intro t
    have hs : 0 < ((c : ℂ) + t * I).re := by simpa using hc
    rw [(hasMellin_hat hs).2]
    have h0 := sline_ne_zero hc t
    have h1 := sline_add_one_ne_zero hc t
    field_simp
    ring
  have hVI : VerticalIntegrable (mellin hat) c :=
    (integrable_kernC hc).congr (ae_of_all _ fun t => (hmel t).symm)
  have hconv : MellinConvergent hat (c : ℂ) := (hasMellin_hat (s := (c : ℂ)) (by simpa using hc)).1
  have key := mellinInv_mellin_eq c hat hu hconv hVI (continuousAt_hat hu)
  rw [mellinInv, hat_of_pos hu] at key
  simp only [hmel, smul_eq_mul, Complex.real_smul] at key
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have h2 : (((1 / (2 * Real.pi) : ℝ)) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ := by
    push_cast
    ring
  rw [h2] at key
  rw [← key, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]

end MertensSound.PE
