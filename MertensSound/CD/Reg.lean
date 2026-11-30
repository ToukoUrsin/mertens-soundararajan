/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.ZeroBasics
import MertensSound.Basic

/-!
# CD: the corrected integrand `Gt` (holomorphic on `Re s > 1/2` under RH)
-/

namespace MertensSound.CD

open Complex ZetaMoments MeasureTheory Set Filter Topology

/-- `(s-1) ζ(s)`, with the value `1` at `s = 1`. -/
noncomputable def zetaReg : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem zetaReg_one : zetaReg 1 = 1 := by simp [zetaReg]

theorem zetaReg_of_ne {s : ℂ} (hs : s ≠ 1) : zetaReg s = (s - 1) * riemannZeta s := by
  simp [zetaReg, hs]

theorem differentiable_zetaReg : Differentiable ℂ zetaReg := by
  have h1 : DifferentiableOn ℂ zetaReg (univ \ {1}) := by
    have h0 : DifferentiableOn ℂ (fun s : ℂ => (s - 1) * riemannZeta s) (univ \ {1}) := by
      intro s hs
      have hs1 : s ≠ 1 := by simpa using hs.2
      exact (((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hs1))).differentiableWithinAt
    refine h0.congr ?_
    intro s hs
    exact zetaReg_of_ne (by simpa using hs.2)
  have h2 : ContinuousAt zetaReg 1 := by
    simpa only [zetaReg, continuousAt_update_same] using riemannZeta_residue_one
  have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (f := zetaReg) (s := univ) (c := 1) univ_mem).mp ⟨h1, h2⟩
  exact differentiableOn_univ.mp this

theorem zetaReg_ne_zero (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    zetaReg s ≠ 0 := by
  by_cases h : s = 1
  · rw [h, zetaReg_one]; exact one_ne_zero
  · rw [zetaReg_of_ne h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_half_lt_re hRH hs)

theorem zetaReg_conj (s : ℂ) : zetaReg ((starRingEnd ℂ) s) = (starRingEnd ℂ) (zetaReg s) := by
  by_cases h : s = 1
  · subst h; simp [zetaReg_one]
  · have h' : (starRingEnd ℂ) s ≠ 1 := by
      intro h1
      apply h
      have := congrArg (starRingEnd ℂ) h1
      simpa using this
    rw [zetaReg_of_ne h, zetaReg_of_ne h', riemannZeta_conj]
    simp

/-- The corrected integrand: `wker x h s / ζ(s)` off `s = 1`, and `0` at `s = 1`. -/
noncomputable def Gt (x h : ℝ) (s : ℂ) : ℂ := wker x h s * ((s - 1) / zetaReg s)

theorem Gt_eq (x h : ℝ) {s : ℂ} (hs : s ≠ 1) : Gt x h s = Gker x h s := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [Gt, Gker, zetaReg_of_ne hs, div_mul_eq_div_div, div_self h1, one_div, div_eq_mul_inv]

theorem differentiableAt_wker {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (wker x h) s := by
  have hx' : ((x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hxh' : ((x + h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : x + h ≠ 0)
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hh' : ((h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hd1 : DifferentiableAt ℂ (fun s : ℂ => s + 1) s := by fun_prop
  have hnum : DifferentiableAt ℂ
      (fun s : ℂ => ((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) s :=
    (hd1.const_cpow (Or.inl hxh')).sub (hd1.const_cpow (Or.inl hx'))
  have hden : DifferentiableAt ℂ (fun s : ℂ => (h : ℂ) * s * (s + 1)) s := by fun_prop
  have hne : (h : ℂ) * s * (s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hh' hs0) hs1
  have := hnum.div hden hne
  exact this

theorem differentiableAt_Gt (hRH : RiemannHypothesis) {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (Gt x h) s := by
  unfold Gt
  exact (differentiableAt_wker hx hh (by linarith)).mul
    ((differentiableAt_id.sub_const 1).div differentiable_zetaReg.differentiableAt
      (zetaReg_ne_zero hRH hs))

theorem differentiableOn_Gt (hRH : RiemannHypothesis) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    DifferentiableOn ℂ (Gt x h) {s : ℂ | 1 / 2 < s.re} :=
  fun _ hs => (differentiableAt_Gt hRH hx hh hs).differentiableWithinAt

/-- `Gt` is real on the positive real axis. -/
theorem Gt_ofReal_im {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (u : ℝ) : (Gt x h (u : ℂ)).im = 0 := by
  have hw : wker x h (u : ℂ) =
      (((x + h) ^ (u + 1) - x ^ (u + 1)) / (h * u * (u + 1)) : ℝ) := by
    unfold wker
    have e : ((u : ℂ) + 1) = ((u + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ x + h),
      ← Complex.ofReal_cpow hx.le]
    push_cast
    rfl
  have hz : ((((u : ℂ) - 1) / zetaReg (u : ℂ))).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [map_div₀, ← zetaReg_conj]
    simp
  rw [Gt, hw, Complex.im_ofReal_mul, hz, mul_zero]

end MertensSound.CD
