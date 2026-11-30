/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.FS.Assemble

/-!
# FS: Soundararajan's bound for the Mertens function from the milestones
-/

namespace MertensSound.FS

open Real Complex Filter

theorem final (hRH : RiemannHypothesis) (hLB : MertensSound.LowerBoundCrude)
    (hTY : MertensSound.TypicalLower) (hAT : MertensSound.AtypicalCount)
    (hAll : MertensSound.AllTypical) (hPE : MertensSound.PerronSmooth)
    (hKB : MertensSound.KernelBound) (hCD : MertensSound.ContourBound)
    (hOpt : MertensSound.BlockOpt) :
    MertensSound.SoundararajanBound := by
  obtain ⟨Cb, hCb, hLB'⟩ := crude_normalize hLB
  obtain ⟨Ct, T0t, hCt, hTY'⟩ := typ_normalize hTY
  obtain ⟨Ca, B, T0a, hAT'⟩ := hAT
  obtain ⟨T0l, hAll'⟩ := hAll
  obtain ⟨Cp, hPE'⟩ := hPE
  obtain ⟨x1, hOpt'⟩ := hOpt B Ca (Ct + 4)
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.mp ((eventually_TOK Ct).and
    ((Filter.eventually_ge_atTop T0t).and ((Filter.eventually_ge_atTop T0a).and
      (Filter.eventually_ge_atTop T0l))))
  have hLL : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hES : Tendsto (fun x : ℝ => Real.exp (√(Real.log x))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hev : ∀ᶠ x : ℝ in atTop, x1 ≤ x ∧ 3 ≤ x ∧ 16 ≤ Real.log x ∧ Real.log x ^ 2 ≤ √x ∧
      T1 ≤ Real.exp (√(Real.log x)) ∧ 2 ≤ Real.log (Real.log x) ∧
      Ct + 4 ≤ Real.log (Real.log x) ∧ 2 + 6 * Cb ≤ Real.log (Real.log x) := by
    filter_upwards [eventually_ge_atTop x1, eventually_ge_atTop 3,
      Real.tendsto_log_atTop.eventually_ge_atTop 16, eventually_hh,
      hES.eventually_ge_atTop T1, hLL.eventually_ge_atTop 2,
      hLL.eventually_ge_atTop (Ct + 4), hLL.eventually_ge_atTop (2 + 6 * Cb)]
      with x a b c d e f g h
    exact ⟨a, b, c, d, e, f, g, h⟩
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨|Cp| + 28 * Real.exp 3 + 14 * Real.exp 2 + 2 * Real.exp 4, x0, fun x hx => ?_⟩
  obtain ⟨a, b, c, d, e, f, g, h⟩ := hx0 x hx
  have hG : ∀ T : ℝ, Real.exp (√(Real.log x)) ≤ T →
      TOK Ct T ∧ T0t ≤ T ∧ T0a ≤ T ∧ ∀ m : ℕ, AllTyp T (Vhi T) m := by
    intro T hT
    obtain ⟨tok, h1, h2, h3⟩ := hT1 T (le_trans e hT)
    refine ⟨tok, h1, h2, fun m t _ _ => ?_⟩
    have h4 := Nat.le_ceil (Real.log T / Real.log (Real.log T))
    have h5 := Nat.ceil_lt_add_one tok.div_nonneg
    exact hAll' T (Vhi T) t h3 h4 h5.le
  rw [← Real.sqrt_eq_rpow]
  exact final_x hRH hKB hCb hLB' hCt hTY' hAT' (fun T V => hOpt' x T V a)
    (fun N => hPE' x N b) hCD b c d f g h hG

#print axioms final

end MertensSound.FS
