/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import ZetaMoments.ZeroBasics

/-!
# FB: elementary facts about the Fejér kernel, and summability of the zero sum
-/

namespace MertensSound.FB

open Complex ZetaMoments

theorem fejer_nonneg (u : ℝ) : 0 ≤ fejer u := sq_nonneg _

theorem fejer_le_one (u : ℝ) : fejer u ≤ 1 := by
  unfold fejer
  have h := Real.abs_sinc_le_one (u / 2)
  calc Real.sinc (u / 2) ^ 2 = |Real.sinc (u / 2)| ^ 2 := (sq_abs _).symm
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 1 := one_pow 2

theorem continuous_fejer : Continuous fejer := by
  show Continuous fun u : ℝ => Real.sinc (u / 2) ^ 2
  exact (Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2

/-- K(u) = 2 (1 - cos u) / u² for u ≠ 0. -/
theorem fejer_eq {u : ℝ} (hu : u ≠ 0) : fejer u = 2 * (1 - Real.cos u) / u ^ 2 := by
  unfold fejer
  have h2 : u / 2 ≠ 0 := div_ne_zero hu two_ne_zero
  rw [Real.sinc_of_ne_zero h2]
  have hs : Real.sin (u / 2) ^ 2 = (1 - Real.cos u) / 2 := by
    have h1 := Real.cos_two_mul (u / 2)
    have h3 := Real.sin_sq_add_cos_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h1
    linarith
  rw [div_pow, hs]
  field_simp

theorem fejer_le_inv {u : ℝ} (hu : u ≠ 0) : fejer u ≤ 4 / u ^ 2 := by
  rw [fejer_eq hu]
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos u]) (sq_nonneg u)

/-- K(L v) ≤ (2 + 8/L²) / (1 + v²). -/
theorem fejer_mul_le {L : ℝ} (hL : 0 < L) (v : ℝ) :
    fejer (L * v) ≤ (2 + 8 / L ^ 2) / (1 + v ^ 2) := by
  have hpos : 0 < 1 + v ^ 2 := by positivity
  have h8 : 0 ≤ 8 / L ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  rcases le_or_gt (v ^ 2) 1 with h | h
  · calc fejer (L * v) * (1 + v ^ 2) ≤ 1 * 2 :=
          mul_le_mul (fejer_le_one _) (by linarith) hpos.le zero_le_one
      _ ≤ 2 + 8 / L ^ 2 := by linarith
  · have hv : v ≠ 0 := by
      rintro rfl
      norm_num at h
    have hLv : L * v ≠ 0 := mul_ne_zero hL.ne' hv
    have hv2 : 0 < v ^ 2 := by positivity
    calc fejer (L * v) * (1 + v ^ 2) ≤ 4 / (L * v) ^ 2 * (2 * v ^ 2) :=
          mul_le_mul (fejer_le_inv hLv) (by linarith) hpos.le (by positivity)
      _ = 8 / L ^ 2 := by
          rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
          ring
      _ ≤ 2 + 8 / L ^ 2 := by linarith

/-- Under RH the Fejér sum over zeros converges (for any centre and any positive scale). -/
theorem summable_fejer (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (c : ℝ) :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * fejer (L * ((ρ : ℂ).im - c))) := by
  have hs := (summable_xiMult_div_norm_sub_sq (((3 / 2 : ℝ) : ℂ) + (c : ℂ) * I)).mul_left
    (2 + 8 / L ^ 2)
  refine Summable.of_nonneg_of_le
    (fun ρ => mul_nonneg (Nat.cast_nonneg _) (fejer_nonneg _)) (fun ρ => ?_) hs
  have hre : ((((3 / 2 : ℝ) : ℂ) + (c : ℂ) * I)).re = 3 / 2 := by simp
  have him : ((((3 / 2 : ℝ) : ℂ) + (c : ℂ) * I)).im = c := by simp
  have hn : ‖((3 / 2 : ℝ) : ℂ) + (c : ℂ) * I - (ρ : ℂ)‖ ^ 2 = 1 + ((ρ : ℂ).im - c) ^ 2 := by
    rw [norm_sub_xiZero_sq hRH, hre, him]
    ring
  rw [hn]
  have h := fejer_mul_le hL ((ρ : ℂ).im - c)
  calc (xiMult ρ : ℝ) * fejer (L * ((ρ : ℂ).im - c))
      ≤ (xiMult ρ : ℝ) * ((2 + 8 / L ^ 2) / (1 + ((ρ : ℂ).im - c) ^ 2)) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = (2 + 8 / L ^ 2) * ((xiMult ρ : ℝ) / (1 + ((ρ : ℂ).im - c) ^ 2)) := by ring

end MertensSound.FB
