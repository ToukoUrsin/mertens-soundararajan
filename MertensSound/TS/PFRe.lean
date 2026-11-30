/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.Basic
import ZetaMoments.ZeroBasics
import ZetaMoments.PFb.Main
import ZetaMoments.OSb.Main

/-!
# TS: real part of the partial fraction expansion of `ζ'/ζ`

`Re ζ'/ζ(s) = K₀ - Re 1/(s-1) + F(s) - Re ∑_k trivTerm s k` with `K₀ = Re K + ∑_ρ m_ρ Re(1/ρ)`.
-/

namespace MertensSound.TS

open ZetaMoments Complex

theorem logDeriv_re_eq : ∃ K0 : ℝ, ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s ≠ 0 →
    Summable (trivTerm s) ∧
    (logDeriv riemannZeta s).re
      = K0 - (1 / (s - 1)).re + zeroSumRe s - (∑' k : ℕ, trivTerm s k).re := by
  obtain ⟨K, hK⟩ := ZetaMoments.PFb.partialFractions
  have hS0 := summable_xiMult_mul_inv_re
  refine ⟨K.re + ∑' ρ : XiZero, (xiMult ρ : ℝ) * (1 / (ρ : ℂ)).re, fun s hre hne hz => ?_⟩
  obtain ⟨hSρ, hSk, heq⟩ := hK s hre hne hz
  have hS1 := summable_xiMult_mul_inv_sub_re s
  have hZ : (∑' ρ : XiZero, (xiMult ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re
      = zeroSumRe s + ∑' ρ : XiZero, (xiMult ρ : ℝ) * (1 / (ρ : ℂ)).re := by
    rw [Complex.re_tsum hSρ]
    unfold zeroSumRe
    rw [← hS1.tsum_add hS0]
    refine tsum_congr fun ρ => ?_
    rw [ZetaMoments.OSb.natCast_mul_re', Complex.add_re]
    ring
  refine ⟨hSk, ?_⟩
  rw [heq]
  simp only [Complex.sub_re, Complex.add_re]
  rw [hZ]
  ring

end MertensSound.TS
