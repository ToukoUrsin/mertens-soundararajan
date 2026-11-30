/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic

/-!
# TYb: pointwise inequalities for the Fejér kernel

`fejer u = (sin(u/2)/(u/2))²`.  The key fact (`kernel_main`) dominates the Poisson kernel
`u/(u²+d²)` by three Fejér kernels: a long one at the centre (weight about `1/u`), a short one at
the centre, and two short ones (centre, and centre shifted by `π/L`) with a small weight.
-/

namespace MertensSound.TYb

open Real

/-- `field_simp`, then `ring` if something is left. -/
macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring) | ring)

lemma fejer_nonneg (u : ℝ) : 0 ≤ fejer u := by unfold fejer; positivity

lemma fejer_zero : fejer 0 = 1 := by simp [fejer]

lemma fejer_mul_sq (u : ℝ) : fejer u * u ^ 2 = 4 * Real.sin (u / 2) ^ 2 := by
  unfold fejer
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have h2 : u / 2 ≠ 0 := div_ne_zero hu two_ne_zero
    rw [Real.sinc_of_ne_zero h2]
    fsr

lemma four_div_pi_sq_le_fejer {u : ℝ} (hu : |u| ≤ π) : 4 / π ^ 2 ≤ fejer u := by
  have hπ := Real.pi_gt_three
  rcases eq_or_ne u 0 with rfl | h0
  · rw [fejer_zero, div_le_one (by positivity)]
    nlinarith
  · have hpos : 0 < u ^ 2 := by positivity
    have h1 : 2 / π * (|u| / 2) ≤ Real.sin (|u| / 2) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have h2 : Real.sin (|u| / 2) ^ 2 = Real.sin (u / 2) ^ 2 := by
      rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, neg_div, Real.sin_neg, neg_sq]
    have h3 : (2 / π * (|u| / 2)) ^ 2 ≤ Real.sin (u / 2) ^ 2 := by
      rw [← h2]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3' : (2 / π * (|u| / 2)) ^ 2 = u ^ 2 / π ^ 2 := by
      have e : 2 / π * (|u| / 2) = |u| / π := by fsr
      rw [e, div_pow, sq_abs]
    rw [h3'] at h3
    have hm := fejer_mul_sq u
    have h4 : 4 / π ^ 2 * u ^ 2 ≤ fejer u * u ^ 2 := by
      rw [hm]
      have : 4 / π ^ 2 * u ^ 2 = 4 * (u ^ 2 / π ^ 2) := by ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_right h4 hpos

lemma one_sub_le_sinc (x : ℝ) : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
  have key : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 6 ≤ Real.sinc y := by
    intro y hy
    rcases hy.eq_or_lt with rfl | hy
    · simp
    · rw [Real.sinc_of_ne_zero hy.ne', le_div_iff₀ hy]
      have h := Real.sin_gt_sub_cube hy
      have e : (1 - y ^ 2 / 6) * y = y - y ^ 3 / 6 := by ring
      rw [e]
      exact h.le
  rcases le_total 0 x with hx | hx
  · exact key x hx
  · have h := key (-x) (by linarith)
    rwa [Real.sinc_neg, neg_sq] at h

lemma one_sub_le_fejer (u : ℝ) : 1 - u ^ 2 / 12 ≤ fejer u := by
  unfold fejer
  have h := one_sub_le_sinc (u / 2)
  by_cases hc : 0 ≤ 1 - (u / 2) ^ 2 / 6
  · have h2 := pow_le_pow_left₀ hc h 2
    nlinarith [sq_nonneg (u ^ 2)]
  · have h3 : 0 ≤ Real.sinc (u / 2) ^ 2 := sq_nonneg _
    rw [not_le] at hc
    nlinarith

lemma poisson_le_fejer (u : ℝ) :
    1 / (1 + u ^ 2) ≤ π ^ 2 / 2 * (fejer u + fejer (u - π)) := by
  have h1 := fejer_mul_sq u
  have h2 := fejer_mul_sq (u - π)
  have hc : Real.sin ((u - π) / 2) ^ 2 = Real.cos (u / 2) ^ 2 := by
    rw [sub_div, Real.sin_sub_pi_div_two, neg_sq]
  rw [hc] at h2
  have hsc := Real.sin_sq_add_cos_sq (u / 2)
  have hf1 := fejer_nonneg u
  have hf2 := fejer_nonneg (u - π)
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  have hp1 : (1 : ℝ) ≤ π ^ 2 := by nlinarith
  have hpu : 0 ≤ (π ^ 2 - 1) * u ^ 2 := mul_nonneg (sub_nonneg.2 hp1) (sq_nonneg u)
  have hb1 : u ^ 2 ≤ 2 * π ^ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg u]
  have hb2 : (u - π) ^ 2 ≤ 2 * π ^ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u + π), sq_nonneg u]
  have h4 : 4 ≤ (fejer u + fejer (u - π)) * (2 * π ^ 2 * (1 + u ^ 2)) := by
    have e1 := mul_le_mul_of_nonneg_left hb1 hf1
    have e2 := mul_le_mul_of_nonneg_left hb2 hf2
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The pointwise kernel inequality. -/
lemma kernel_main {L η u d : ℝ} (hL : 0 < L) (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hu : 0 < u) :
    u / (u ^ 2 + d ^ 2) ≤
      (1 + η) / ((1 + η / 2) * u) * fejer ((1 + η) * L * d)
        + u / (u ^ 2 + (η / L) ^ 2) * (π ^ 2 / 4) * fejer (L * d)
        + u * π ^ 2 * L ^ 2 * (fejer (L * d) + fejer (L * d - π)) := by
  have hπ := Real.pi_gt_three
  have hf1 := fejer_nonneg ((1 + η) * L * d)
  have hf2 := fejer_nonneg (L * d)
  have hf3 := fejer_nonneg (L * d - π)
  have hden : 0 < u ^ 2 + d ^ 2 := by positivity
  have hA : 0 ≤ (1 + η) / ((1 + η / 2) * u) * fejer ((1 + η) * L * d) := by positivity
  have hB : 0 ≤ u / (u ^ 2 + (η / L) ^ 2) * (π ^ 2 / 4) * fejer (L * d) := by positivity
  have hD : 0 ≤ u * π ^ 2 * L ^ 2 * (fejer (L * d) + fejer (L * d - π)) := by positivity
  have habs : |L * d| = L * |d| := by rw [abs_mul, abs_of_pos hL]
  by_cases h1 : |d| ≤ η / L
  · -- the core: |d| ≤ η/L
    have hLd : |L * d| ≤ η := by
      rw [habs]
      calc L * |d| ≤ L * (η / L) := mul_le_mul_of_nonneg_left h1 hL.le
        _ = η := by fsr
    have hLd2 : (L * d) ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs (L * d)]
      exact pow_le_pow_left₀ (abs_nonneg _) hLd 2
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((1 + η) * L * d) ^ 2 := ⟨_, rfl⟩
    have hW0 : 0 ≤ W := by rw [hW]; positivity
    have hW1 : W ≤ 9 / 8 * η := by
      have e : W = (1 + η) ^ 2 * (L * d) ^ 2 := by rw [hW]; ring
      have h9 : (1 + η) ^ 2 ≤ 9 / 4 := by nlinarith
      calc W = (1 + η) ^ 2 * (L * d) ^ 2 := e
        _ ≤ 9 / 4 * η ^ 2 := mul_le_mul h9 hLd2 (sq_nonneg _) (by norm_num)
        _ ≤ 9 / 8 * η := by nlinarith
    have hWη : W * η ≤ W * (1 / 2) := mul_le_mul_of_nonneg_left hη2 hW0
    have hk : (1 + η / 2) / (1 + η) ≤ fejer ((1 + η) * L * d) := by
      refine le_trans ?_ (one_sub_le_fejer _)
      rw [← hW, div_le_iff₀ (by positivity)]
      nlinarith
    have e1 : u / (u ^ 2 + d ^ 2) ≤ 1 / u := by
      rw [div_le_div_iff₀ hden hu]
      nlinarith [sq_nonneg d]
    have e2 : 1 / u = (1 + η) / ((1 + η / 2) * u) * ((1 + η / 2) / (1 + η)) := by
      fsr
    have e3 : 1 / u ≤ (1 + η) / ((1 + η / 2) * u) * fejer ((1 + η) * L * d) := by
      rw [e2]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    linarith
  · rw [not_le] at h1
    have hd2 : (η / L) ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs d]
      exact pow_le_pow_left₀ (by positivity) h1.le 2
    by_cases h2 : |d| ≤ π / L
    · -- the first shell: η/L < |d| ≤ π/L
      have hLd : |L * d| ≤ π := by
        rw [habs]
        calc L * |d| ≤ L * (π / L) := mul_le_mul_of_nonneg_left h2 hL.le
          _ = π := by fsr
      have hk := four_div_pi_sq_le_fejer hLd
      have e1 : u / (u ^ 2 + d ^ 2) ≤ u / (u ^ 2 + (η / L) ^ 2) :=
        div_le_div_of_nonneg_left hu.le (by positivity) (by linarith)
      have e0 : π ^ 2 / 4 * (4 / π ^ 2) = 1 := by fsr
      have e2 : u / (u ^ 2 + (η / L) ^ 2)
          = u / (u ^ 2 + (η / L) ^ 2) * (π ^ 2 / 4) * (4 / π ^ 2) := by
        rw [mul_assoc, e0, mul_one]
      have e3 : u / (u ^ 2 + (η / L) ^ 2)
          ≤ u / (u ^ 2 + (η / L) ^ 2) * (π ^ 2 / 4) * fejer (L * d) := by
        calc u / (u ^ 2 + (η / L) ^ 2)
            = u / (u ^ 2 + (η / L) ^ 2) * (π ^ 2 / 4) * (4 / π ^ 2) := e2
          _ ≤ u / (u ^ 2 + (η / L) ^ 2) * (π ^ 2 / 4) * fejer (L * d) :=
            mul_le_mul_of_nonneg_left hk (by positivity)
      linarith
    · -- far away: |d| > π/L
      rw [not_le] at h2
      have hLd : π < |L * d| := by
        rw [habs]
        calc π = L * (π / L) := by fsr
          _ < L * |d| := mul_lt_mul_of_pos_left h2 hL
      have hLd2 : 1 ≤ (L * d) ^ 2 := by
        rw [← sq_abs (L * d)]
        nlinarith
      have hp := poisson_le_fejer (L * d)
      have hone : 0 < 1 + (L * d) ^ 2 := by positivity
      have e1 : u / (u ^ 2 + d ^ 2) ≤ 2 * u * L ^ 2 / (1 + (L * d) ^ 2) := by
        rw [div_le_div_iff₀ hden hone]
        have a1 : 0 ≤ u * ((L * d) ^ 2 - 1) := mul_nonneg hu.le (sub_nonneg.2 hLd2)
        have a2 : 0 ≤ u * L ^ 2 * u ^ 2 := by positivity
        nlinarith
      have e2 : 2 * u * L ^ 2 / (1 + (L * d) ^ 2)
          = u * π ^ 2 * L ^ 2 * (2 / π ^ 2 * (1 / (1 + (L * d) ^ 2))) := by
        fsr
      have e3 : 2 / π ^ 2 * (1 / (1 + (L * d) ^ 2)) ≤ fejer (L * d) + fejer (L * d - π) := by
        have h := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2 / π ^ 2)
        have e : 2 / π ^ 2 * (π ^ 2 / 2 * (fejer (L * d) + fejer (L * d - π)))
            = fejer (L * d) + fejer (L * d - π) := by fsr
        rw [e] at h
        exact h
      have e4 : 2 * u * L ^ 2 / (1 + (L * d) ^ 2)
          ≤ u * π ^ 2 * L ^ 2 * (fejer (L * d) + fejer (L * d - π)) := by
        rw [e2]
        exact mul_le_mul_of_nonneg_left e3 (by positivity)
      linarith

end MertensSound.TYb
