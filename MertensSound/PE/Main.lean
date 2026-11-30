/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.PE.Kernel
import MertensSound.PE.Assemble
import MertensSound.PE.Numeric

/-!
# PE: KernelBound and PerronSmooth
-/

namespace MertensSound.PE

open Complex MeasureTheory Set

theorem kernelBound : MertensSound.KernelBound := kernelBound_aux

theorem perronSmooth : MertensSound.PerronSmooth := by
  refine ⟨60002, ?_⟩
  intro x N hx hxN
  have hx0 : 0 < x := by linarith
  obtain ⟨hL1, hh1, hc, hK0, hnum⟩ := numeric hx
  have hh0 : 0 < hlen x := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨hGint, hRe⟩ := perron_half hx0 hh0 hc
  have htail := tail_bound hx0 hh0 hc hN0
  have hdiff := M1_diff hx0.le hh0
  have hun := setIntegral_union (s := Ioc (0 : ℝ) N) (t := Ioi (N : ℝ))
    (f := fun t : ℝ => Gker x (hlen x) ((cline x : ℂ) + t * I))
    (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hGint.integrableOn hGint.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi hN0.le, ← intervalIntegral.integral_of_le hN0.le] at hun
  have hre2 := congrArg Complex.re hun
  rw [add_re, hRe] at hre2
  have htre := (Complex.abs_re_le_norm _).trans htail
  refine (final_combine (by linarith [Real.pi_gt_three]) hre2 hdiff htre).trans ?_
  have hKN : 2 * (x + hlen x) ^ (cline x + 1) / hlen x * (1 + 1 / (cline x - 1)) * (N : ℝ)⁻¹
      ≤ 2 * (x + hlen x) ^ (cline x + 1) / hlen x * (1 + 1 / (cline x - 1)) * x⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ hx0 hxN) hK0
  have hh : hlen x = Real.sqrt x * Real.log x ^ 2 := rfl
  have hfin : 60002 * Real.sqrt x * Real.log x ^ 2 = 60002 * (Real.sqrt x * Real.log x ^ 2) := by
    ring
  rw [hfin]
  linarith

end MertensSound.PE

#print axioms MertensSound.PE.kernelBound
#print axioms MertensSound.PE.perronSmooth
