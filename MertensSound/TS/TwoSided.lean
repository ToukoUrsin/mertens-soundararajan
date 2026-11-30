/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.TS.Triv
import MertensSound.TS.PFRe

/-!
# TS1: `Re ζ'/ζ(s) = F(s) - (1/2) log|t| + O(1)` in vertical strips (unconditional)
-/

namespace MertensSound.TS

open ZetaMoments Complex

theorem twoSided : MertensSound.TwoSided := by
  obtain ⟨K0, hK⟩ := logDeriv_re_eq
  intro σmax
  refine ⟨|K0| + 1 + (|σmax| / 2 + 1 / 2 + 1 / 4 * Real.log 5)
    + 1 / 2 * Real.log (2 + |σmax|), ?_⟩
  intro s hs1 hs2 ht hz
  have hre : 0 < s.re := by linarith
  have hne : s ≠ 1 := by
    intro h
    have him : s.im = 0 := by rw [h]; simp
    rw [him, abs_zero] at ht
    linarith
  obtain ⟨hSk, heq⟩ := hK s hre hne hz
  have hM : s.re ≤ |σmax| := hs2.trans (le_abs_self _)
  have hT1 := ZetaMoments.OSb.re_tsum_trivTerm_le s |σmax| hre.le hM ht hSk
  have hT2 := re_tsum_trivTerm_ge s |σmax| hre.le hM ht hSk
  have hnorm : ‖1 / (s - 1)‖ ≤ 1 := by
    have h1 : 1 ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
      linarith
    rw [norm_div, norm_one, div_le_one (by linarith)]
    exact h1
  have hP := abs_le.1 ((Complex.abs_re_le_norm (1 / (s - 1))).trans hnorm)
  have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h6 : 0 ≤ Real.log (2 + |σmax|) := Real.log_nonneg (by linarith [abs_nonneg σmax])
  have hK1 := le_abs_self K0
  have hK2 := neg_abs_le K0
  have hσ0 := abs_nonneg σmax
  rw [heq, abs_le]
  constructor <;> linarith [hP.1, hP.2]

end MertensSound.TS

#print axioms MertensSound.TS.twoSided
