/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import ZetaMoments.ZeroBasics
import ZetaMoments.LZa.Path
import MertensSound.TS.Triv

/-!
# TS: moving from `2 + it` to `σ + it` under RH (core of LowerBoundCrude)

`ψ(u) = A log(u-1/2) + |K₀| u - log|ζ(u+it)| - (1/2) log((u-1)²+t²)` is nondecreasing on `[σ, 2]`
(`t ≠ 0`): by partial fractions `Re ζ'/ζ(s) + Re 1/(s-1) = K₀ + F(s) - Re ∑ trivTerm ≤ |K₀| + F(s)`
and `F(u+it) ≤ A/(u-1/2)`.
-/

namespace MertensSound.TS

open ZetaMoments Complex ZetaMoments.LZa

lemma aux_field (a X : ℝ) (ha : 0 < a) : a * (9 / 4 / a ^ 2 * X) = 9 / 4 * X / a := by
  field_simp

/-- Under RH, `F(u+it) ≤ (9/4) (∑ m_ρ/(1+(t-γ)²)) / (u-1/2)` for `1/2 < u ≤ 2`. -/
lemma zeroSumRe_le_density (hRH : RiemannHypothesis) (u t : ℝ) (hu1 : 1 / 2 < u) (hu2 : u ≤ 2)
    (hsum : Summable (fun ρ : XiZero => (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2))) :
    zeroSumRe ((u : ℂ) + (t : ℂ) * I)
      ≤ 9 / 4 * (∑' ρ : XiZero, (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) / (u - 1 / 2) := by
  have hre : ((u : ℂ) + (t : ℂ) * I).re = u := by simp
  have him : ((u : ℂ) + (t : ℂ) * I).im = t := by simp
  have ha : 0 < u - 1 / 2 := by linarith
  rw [zeroSumRe_eq hRH, hre]
  have hterm : ∀ ρ : XiZero, (xiMult ρ : ℝ) / ‖(u : ℂ) + (t : ℂ) * I - (ρ : ℂ)‖ ^ 2
      ≤ 9 / 4 / (u - 1 / 2) ^ 2 * ((xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) := by
    intro ρ
    rw [norm_sub_xiZero_sq hRH, hre, him]
    have hm : (0 : ℝ) ≤ xiMult ρ := Nat.cast_nonneg _
    have ha2 : 0 < (u - 1 / 2) ^ 2 := pow_pos ha 2
    have ha3 : (u - 1 / 2) ^ 2 ≤ 9 / 4 := by nlinarith
    have hden1 : 0 < (u - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2 :=
      add_pos_of_pos_of_nonneg ha2 (sq_nonneg _)
    have hden2 : 0 < (u - 1 / 2) ^ 2 * (1 + (t - (ρ : ℂ).im) ^ 2) := mul_pos ha2 (by positivity)
    have key : 1 / ((u - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2)
        ≤ 9 / 4 / (u - 1 / 2) ^ 2 * (1 / (1 + (t - (ρ : ℂ).im) ^ 2)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hden1 hden2]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 9 / 4 - (u - 1 / 2) ^ 2)
        (sq_nonneg (t - (ρ : ℂ).im))]
    calc (xiMult ρ : ℝ) / ((u - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2)
        = (xiMult ρ : ℝ) * (1 / ((u - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2)) := by ring
      _ ≤ (xiMult ρ : ℝ) * (9 / 4 / (u - 1 / 2) ^ 2 * (1 / (1 + (t - (ρ : ℂ).im) ^ 2))) :=
          mul_le_mul_of_nonneg_left key hm
      _ = _ := by ring
  have hle := (summable_xiMult_div_norm_sub_sq ((u : ℂ) + (t : ℂ) * I)).tsum_le_tsum hterm
    (hsum.mul_left _)
  rw [tsum_mul_left] at hle
  calc (u - 1 / 2) * ∑' ρ : XiZero, (xiMult ρ : ℝ) / ‖(u : ℂ) + (t : ℂ) * I - (ρ : ℂ)‖ ^ 2
      ≤ (u - 1 / 2) * (9 / 4 / (u - 1 / 2) ^ 2
          * ∑' ρ : XiZero, (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
        mul_le_mul_of_nonneg_left hle ha.le
    _ = _ := aux_field _ _ ha

/-- Under RH: moving from `2 + it` to `σ + it` (`t ≠ 0`), given `F(u+it) ≤ A/(u-1/2)`. -/
theorem log_norm_zeta_ge_aux (hRH : RiemannHypothesis) {K0 : ℝ}
    (hK : ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s ≠ 0 → Summable (trivTerm s) ∧
      (logDeriv riemannZeta s).re
        = K0 - (1 / (s - 1)).re + zeroSumRe s - (∑' k : ℕ, trivTerm s k).re)
    (σ t A : ℝ) (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) (ht : t ≠ 0)
    (hA : ∀ u : ℝ, 1 / 2 < u → u ≤ 2 → zeroSumRe ((u : ℂ) + (t : ℂ) * I) ≤ A / (u - 1 / 2)) :
    Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I)‖
        - A * (Real.log (3 / 2) - Real.log (σ - 1 / 2)) - 3 / 2 * |K0|
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ := by
  have hre : ∀ u : ℝ, ((u : ℂ) + (t : ℂ) * I).re = u := fun u => by simp
  have hpt : ∀ u : ℝ, 1 / 2 < u → riemannZeta ((u : ℂ) + (t : ℂ) * I) ≠ 0 := fun u hu =>
    riemannZeta_ne_zero_of_half_lt_re hRH (by rw [hre]; exact hu)
  have hne1 : ∀ u : ℝ, (u : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro u h
    have h' := congrArg Complex.im h
    simp at h'
    exact ht h'
  have ht2 : 0 < t * t := mul_self_pos.2 ht
  have hq : ∀ u : ℝ, 0 < (u - 1) * (u - 1) + t * t := fun u =>
    add_pos_of_nonneg_of_pos (mul_self_nonneg _) ht2
  have hd : ∀ u ∈ Set.Icc σ 2, HasDerivAt
      (fun u : ℝ => A * Real.log (u - 1 / 2) + |K0| * u
        - Real.log ‖riemannZeta ((u : ℂ) + (t : ℂ) * I)‖
        - 1 / 2 * Real.log ((u - 1) * (u - 1) + t * t))
      (A / (u - 1 / 2) + |K0| - (logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)).re
        - (u - 1) / ((u - 1) * (u - 1) + t * t)) u := by
    intro u hu
    have hu' : 1 / 2 < u := lt_of_lt_of_le hσ1 hu.1
    have h1 := hasDerivAt_log_norm_riemannZeta u t (hne1 u) (hpt u hu')
    have hlin : HasDerivAt (fun u : ℝ => u - 1 / 2) 1 u := (hasDerivAt_id' u).sub_const (1 / 2)
    have h2 : HasDerivAt (fun u : ℝ => A * Real.log (u - 1 / 2)) (A / (u - 1 / 2)) u :=
      ((hlin.log (by linarith)).const_mul A).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u : ℝ => |K0| * u) |K0| u :=
      ((hasDerivAt_id' u).const_mul |K0|).congr_deriv (by ring)
    have hl1 : HasDerivAt (fun u : ℝ => u - 1) 1 u := (hasDerivAt_id' u).sub_const 1
    have hqd : HasDerivAt (fun u : ℝ => (u - 1) * (u - 1) + t * t)
        (1 * (u - 1) + (u - 1) * 1) u := (hl1.mul hl1).add_const (t * t)
    have h4 : HasDerivAt (fun u : ℝ => 1 / 2 * Real.log ((u - 1) * (u - 1) + t * t))
        ((u - 1) / ((u - 1) * (u - 1) + t * t)) u :=
      ((hqd.log (hq u).ne').const_mul (1 / 2)).congr_deriv (by ring)
    exact ((h2.add h3).sub h1).sub h4
  have h0 : ∀ u ∈ Set.Icc σ 2, 0 ≤ A / (u - 1 / 2) + |K0|
      - (logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)).re
      - (u - 1) / ((u - 1) * (u - 1) + t * t) := by
    intro u hu
    have hu' : 1 / 2 < u := lt_of_lt_of_le hσ1 hu.1
    obtain ⟨hSk, heq⟩ := hK _ (by rw [hre]; linarith) (hne1 u) (hpt u hu')
    have hT := re_tsum_trivTerm_nonneg _ (by rw [hre]; linarith) hSk
    have hF := hA u hu' hu.2
    have hP : (1 / ((u : ℂ) + (t : ℂ) * I - 1)).re = (u - 1) / ((u - 1) * (u - 1) + t * t) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      simp
    rw [heq, hP]
    linarith [le_abs_self K0]
  have key : A * Real.log (σ - 1 / 2) + |K0| * σ
        - Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖
        - 1 / 2 * Real.log ((σ - 1) * (σ - 1) + t * t)
      ≤ A * Real.log ((2 : ℝ) - 1 / 2) + |K0| * 2
        - Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I)‖
        - 1 / 2 * Real.log (((2 : ℝ) - 1) * ((2 : ℝ) - 1) + t * t) :=
    le_of_hasDerivAt_nonneg hσ2 hd h0
  have e1 : Real.log ((2 : ℝ) - 1 / 2) = Real.log (3 / 2) := by norm_num
  have hs1 : (0 : ℝ) ≤ 2 - σ := by linarith
  have hs2 : (0 : ℝ) ≤ σ := by linarith
  have hs3 : 0 ≤ (2 - σ) * σ := mul_nonneg hs1 hs2
  have hs4 : (σ - 1) * (σ - 1) + t * t ≤ ((2 : ℝ) - 1) * ((2 : ℝ) - 1) + t * t := by
    nlinarith
  have e2 : Real.log ((σ - 1) * (σ - 1) + t * t)
      ≤ Real.log (((2 : ℝ) - 1) * ((2 : ℝ) - 1) + t * t) :=
    Real.log_le_log (hq σ) hs4
  have hK' : abs K0 * (1 / 2) ≤ abs K0 * σ :=
    mul_le_mul_of_nonneg_left hσ1.le (abs_nonneg K0)
  rw [e1] at key
  obtain ⟨Ls, hLs⟩ : ∃ x : ℝ, x = Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ x : ℝ, x = Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
    ⟨_, rfl⟩
  obtain ⟨qs, hqs⟩ : ∃ x : ℝ, x = Real.log ((σ - 1) * (σ - 1) + t * t) := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ x : ℝ, x = Real.log (((2 : ℝ) - 1) * ((2 : ℝ) - 1) + t * t) := ⟨_, rfl⟩
  obtain ⟨la, hla⟩ : ∃ x : ℝ, x = Real.log (σ - 1 / 2) := ⟨_, rfl⟩
  obtain ⟨lb, hlb⟩ : ∃ x : ℝ, x = Real.log (3 / 2) := ⟨_, rfl⟩
  obtain ⟨Ka, hKa⟩ : ∃ x : ℝ, x = abs K0 := ⟨_, rfl⟩
  rw [← hLs, ← hL2, ← hla, ← hlb, ← hKa]
  rw [← hLs, ← hL2, ← hqs, ← hq2, ← hla, ← hlb, ← hKa] at key
  rw [← hqs, ← hq2] at e2
  rw [← hKa] at hK'
  have hexp : A * (lb - la) = A * lb - A * la := by ring
  rw [hexp]
  linarith

end MertensSound.TS
