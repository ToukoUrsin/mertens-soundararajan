/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import MertensSound.TYb.Kernel
import ZetaMoments.ZeroBasics

/-!
# TYb: the zero sum `F(1/2+u+it)` is bounded by three Fejér sums
-/

namespace MertensSound.TYb

open Complex ZetaMoments

/-- The point `1/2 + u + i t`. -/
noncomputable def zpt (t u : ℝ) : ℂ := ((1 / 2 + u : ℝ) : ℂ) + (t : ℂ) * I

@[simp] lemma zpt_re (t u : ℝ) : (zpt t u).re = 1 / 2 + u := by
  rw [zpt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

@[simp] lemma zpt_im (t u : ℝ) : (zpt t u).im = t := by
  rw [zpt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma tsum_le_three {ι : Type*} {g f1 f2 f3 : ι → ℝ} {A B D S1 S2 S3 : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hg : Summable g) (h1 : Summable f1) (h2 : Summable f2)
    (h3 : Summable f3) (hle : ∀ i, g i ≤ A * f1 i + B * f2 i + D * (f2 i + f3 i))
    (b1 : ∑' i, f1 i ≤ S1) (b2 : ∑' i, f2 i ≤ S2) (b3 : ∑' i, f3 i ≤ S3) :
    ∑' i, g i ≤ A * S1 + B * S2 + D * (S2 + S3) := by
  have H : HasSum (fun i => A * f1 i + B * f2 i + D * (f2 i + f3 i))
      (A * ∑' i, f1 i + B * ∑' i, f2 i + D * (∑' i, f2 i + ∑' i, f3 i)) :=
    ((h1.hasSum.mul_left A).add (h2.hasSum.mul_left B)).add
      ((h2.hasSum.add h3.hasSum).mul_left D)
  have h := hasSum_le hle hg.hasSum H
  have e1 := mul_le_mul_of_nonneg_left b1 hA
  have e2 := mul_le_mul_of_nonneg_left b2 hB
  have e3 := mul_le_mul_of_nonneg_left (add_le_add b2 b3) hD
  linarith

/-- Under RH, `F(1/2+u+it)` is bounded by the Fejér sums of lengths `(1+η)L` (centre `t`) and
`L` (centres `t` and `t + π/L`). -/
lemma zeroSumRe_le (hRH : RiemannHypothesis) {L η u t S1 S2 S3 : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) (hu : 0 < u)
    (h1 : Summable (fun ρ : XiZero =>
        (xiMult ρ : ℝ) * fejer ((1 + η) * L * ((ρ : ℂ).im - t))) ∧
      ∑' ρ : XiZero, (xiMult ρ : ℝ) * fejer ((1 + η) * L * ((ρ : ℂ).im - t)) ≤ S1)
    (h2 : Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * fejer (L * ((ρ : ℂ).im - t))) ∧
      ∑' ρ : XiZero, (xiMult ρ : ℝ) * fejer (L * ((ρ : ℂ).im - t)) ≤ S2)
    (h3 : Summable (fun ρ : XiZero =>
        (xiMult ρ : ℝ) * fejer (L * ((ρ : ℂ).im - (t + Real.pi / L)))) ∧
      ∑' ρ : XiZero, (xiMult ρ : ℝ) * fejer (L * ((ρ : ℂ).im - (t + Real.pi / L))) ≤ S3) :
    zeroSumRe (zpt t u) ≤
      (1 + η) / ((1 + η / 2) * u) * S1 + u / (u ^ 2 + (η / L) ^ 2) * (Real.pi ^ 2 / 4) * S2
        + u * Real.pi ^ 2 * L ^ 2 * (S2 + S3) := by
  have hπ := Real.pi_pos
  rw [zeroSumRe_eq hRH, ← tsum_mul_left]
  refine tsum_le_three (by positivity) (by positivity) (by positivity)
    ((summable_xiMult_div_norm_sub_sq (zpt t u)).mul_left _) h1.1 h2.1 h3.1 (fun ρ => ?_)
    h1.2 h2.2 h3.2
  rw [norm_sub_xiZero_sq hRH, zpt_re, zpt_im]
  have hk := kernel_main (d := (ρ : ℂ).im - t) hL hη hη2 hu
  have e : L * ((ρ : ℂ).im - (t + Real.pi / L)) = L * ((ρ : ℂ).im - t) - Real.pi := by fsr
  rw [e]
  have hm : (0 : ℝ) ≤ xiMult ρ := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left hk hm
  have e2 : (1 / 2 + u - 1 / 2) *
      ((xiMult ρ : ℝ) / ((1 / 2 + u - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2))
      = (xiMult ρ : ℝ) * (u / (u ^ 2 + ((ρ : ℂ).im - t) ^ 2)) := by
    rw [show (1 / 2 + u - 1 / 2 : ℝ) = u by ring,
      show (t - (ρ : ℂ).im) ^ 2 = ((ρ : ℂ).im - t) ^ 2 by ring]
    ring
  rw [e2]
  calc (xiMult ρ : ℝ) * (u / (u ^ 2 + ((ρ : ℂ).im - t) ^ 2)) ≤ _ := h
    _ = _ := by ring

end MertensSound.TYb
