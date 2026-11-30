/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# OPT: the two purely algebraic cases of the optimisation over `V`

All logarithms are abstracted into real variables:
`M = log log x`, `LM = log M`, `s = √(log x)`, `w = log log T`, `a = log V`, `lw = log w`,
`b = log log V`, `b' = log log (V+1)`, `Λ = max 0 (log (log x / log T))`.
-/

namespace MertensSound.OPT

/-- Case `V ≤ √(log x) (log log x)^11`: every term is crudely `≤ V M`. -/
theorem core_small (B C₁ C₂ K M q s V w a lw b b' Λ : ℝ)
    (hK : K = 8 * |B| + |C₁| + 2 * |C₂| + 20) (hM : K + 1 ≤ M) (hs : 0 ≤ s)
    (hq0 : 0 ≤ q) (hqM : q ≤ M) (hV : M ^ 2 / 4 ≤ V) (hVs : V ≤ s * M ^ 11)
    (hw0 : 0 ≤ w) (hw : w ≤ 2 * M) (ha : 0 ≤ a) (hlw : lw ≤ q) (hb : b ≤ q) (hb' : b' ≤ q)
    (hΛ : Λ ≤ M / 2) :
    w * B + (-(V * (a - lw)) + 2 * V * b + C₁ * V)
      + ((V + 1) * Λ + 3 * (V + 1) * b' + C₂ * (V + 1)) ≤ s * M ^ 13 := by
  have hB := abs_nonneg B
  have hC1 := abs_nonneg C₁
  have hC2 := abs_nonneg C₂
  have hM21 : 21 ≤ M := by linarith
  have hVM : 5 * M ≤ V := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M - 21) (by linarith : (0 : ℝ) ≤ M)]
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 ≤ V := by linarith
  have e1 : w * B ≤ V * M := by
    have h1 : w * B ≤ w * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hw0
    have h2 : w * |B| ≤ 2 * M * |B| := mul_le_mul_of_nonneg_right hw hB
    have h3 : 2 * |B| ≤ V := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ M)
    linarith
  have e8 : V * q ≤ V * M := mul_le_mul_of_nonneg_left hqM hV0
  have e2 : -(V * (a - lw)) ≤ V * q := by
    have h1 : V * lw ≤ V * q := mul_le_mul_of_nonneg_left hlw hV0
    have h2 : 0 ≤ V * a := mul_nonneg hV0 ha
    linarith
  have e3 : 2 * V * b ≤ 2 * (V * q) := by
    have h1 : V * b ≤ V * q := mul_le_mul_of_nonneg_left hb hV0
    linarith
  have e4 : C₁ * V ≤ |C₁| * V := mul_le_mul_of_nonneg_right (le_abs_self _) hV0
  have e5 : (V + 1) * Λ ≤ V * M := by
    have h1 : (V + 1) * Λ ≤ (V + 1) * (M / 2) := mul_le_mul_of_nonneg_left hΛ (by linarith)
    have h2 : (V + 1) * (M / 2) ≤ 2 * V * (M / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have e6 : 3 * (V + 1) * b' ≤ 6 * (V * q) := by
    have h1 : (V + 1) * b' ≤ (V + 1) * q := mul_le_mul_of_nonneg_left hb' (by linarith)
    have h2 : (V + 1) * q ≤ 2 * V * q := mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  have e7 : C₂ * (V + 1) ≤ 2 * (|C₂| * V) := by
    have h1 : C₂ * (V + 1) ≤ |C₂| * (V + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h2 : |C₂| * (V + 1) ≤ |C₂| * (2 * V) := mul_le_mul_of_nonneg_left (by linarith) hC2
    linarith
  have e9 : |C₁| * V + 2 * (|C₂| * V) ≤ V * M := by
    have h1 : (|C₁| + 2 * |C₂|) * V ≤ M * V := mul_le_mul_of_nonneg_right (by linarith) hV0
    linarith
  have e11 : 12 * (V * M) ≤ s * M ^ 13 := by
    have h1 : V * M ≤ s * M ^ 11 * M := mul_le_mul_of_nonneg_right hVs (by linarith)
    have h2 : 0 ≤ s * M ^ 12 := mul_nonneg hs (by positivity)
    have h3 : s * M ^ 12 * 12 ≤ s * M ^ 12 * M := mul_le_mul_of_nonneg_left (by linarith) h2
    have h4 : s * M ^ 11 * M = s * M ^ 12 := by ring
    have h5 : s * M ^ 12 * M = s * M ^ 13 := by ring
    linarith
  linarith

/-- Case `V > √(log x) (log log x)^11`: the exponent is negative. -/
theorem core_large (B C₁ C₂ K M LM c2 s V w a lw b b' Λ : ℝ)
    (hK : K = 8 * |B| + |C₁| + 2 * |C₂| + 20) (hM : K + 1 ≤ M) (hLM : K ≤ LM)
    (hc0 : 0 ≤ c2) (hc1 : c2 ≤ 1) (hs : 0 ≤ s) (hV : M ^ 2 / 4 ≤ V)
    (hw0 : 0 ≤ w) (hw : w ≤ 2 * M) (hlw : lw ≤ c2 + LM) (hb : b ≤ c2 + LM)
    (hb' : b' ≤ c2 + LM) (hΛ : Λ ≤ M / 2) (hΛa : Λ - a ≤ -(11 * LM) + 2 * c2) :
    w * B + (-(V * (a - lw)) + 2 * V * b + C₁ * V)
      + ((V + 1) * Λ + 3 * (V + 1) * b' + C₂ * (V + 1)) ≤ s * M ^ 13 := by
  have hB := abs_nonneg B
  have hC1 := abs_nonneg C₁
  have hC2 := abs_nonneg C₂
  have hM21 : 21 ≤ M := by linarith
  have hVM : 5 * M ≤ V := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M - 21) (by linarith : (0 : ℝ) ≤ M)]
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hq0 : 0 ≤ c2 + LM := by linarith
  have e1 : w * B ≤ 2 * (V * |B|) := by
    have h1 : w * B ≤ w * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hw0
    have h2 : w * |B| ≤ 2 * M * |B| := mul_le_mul_of_nonneg_right hw hB
    have h3 : M * |B| ≤ V * |B| := mul_le_mul_of_nonneg_right (by linarith) hB
    linarith
  have e2 : V * lw ≤ V * (c2 + LM) := mul_le_mul_of_nonneg_left hlw hV0
  have e3 : V * b ≤ V * (c2 + LM) := mul_le_mul_of_nonneg_left hb hV0
  have e4 : C₁ * V ≤ |C₁| * V := mul_le_mul_of_nonneg_right (le_abs_self _) hV0
  have e5 : V * (Λ - a) ≤ V * (-(11 * LM) + 2 * c2) := mul_le_mul_of_nonneg_left hΛa hV0
  have e6 : (V + 1) * b' ≤ 2 * (V * (c2 + LM)) := by
    have h1 : (V + 1) * b' ≤ (V + 1) * (c2 + LM) := mul_le_mul_of_nonneg_left hb' (by linarith)
    have h2 : (V + 1) * (c2 + LM) ≤ 2 * V * (c2 + LM) :=
      mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  have e7 : C₂ * (V + 1) ≤ 2 * (|C₂| * V) := by
    have h1 : C₂ * (V + 1) ≤ |C₂| * (V + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h2 : |C₂| * (V + 1) ≤ |C₂| * (2 * V) := mul_le_mul_of_nonneg_left (by linarith) hC2
    linarith
  have e8 : V * c2 ≤ V := by
    have := mul_le_mul_of_nonneg_left hc1 hV0
    linarith
  have e9 : V * K ≤ V * LM := mul_le_mul_of_nonneg_left hLM hV0
  have e10 : V * K = 8 * (V * |B|) + |C₁| * V + 2 * (|C₂| * V) + 20 * V := by
    rw [hK]; ring
  have e11 : 0 ≤ V * |B| := mul_nonneg hV0 hB
  have e12 : 0 ≤ s * M ^ 13 := mul_nonneg hs (by positivity)
  have e13 : 0 ≤ |C₁| * V := mul_nonneg hC1 hV0
  have e14 : 0 ≤ |C₂| * V := mul_nonneg hC2 hV0
  linarith

end MertensSound.OPT
