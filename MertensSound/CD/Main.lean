/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.CD.Rect

/-!
# CD: the staircase contour deformation `ContourBound` (under RH)
-/

namespace MertensSound.CD

open Complex ZetaMoments MeasureTheory Set Filter Topology

/-- The statement of `MertensSound.ContourBound`, written out again in this file: the three sums
are separate terms. The two definitions are the same (see `contourBound` below). -/
def ContourBoundSep : Prop :=
  ∀ (x h c : ℝ) (N : ℕ) (σ : ℕ → ℝ), 0 < x → 0 < h → 1 < c → 1 ≤ N →
    (∀ n, 1 / 2 < σ n ∧ σ n ≤ c) →
    |(∫ t in (0 : ℝ)..(N : ℝ), Gker x h ((c : ℂ) + (t : ℂ) * I)).re|
      ≤ (∑ n ∈ Finset.range N,
          ∫ t in (n : ℝ)..((n : ℝ) + 1), ‖Gker x h ((σ n : ℂ) + (t : ℂ) * I)‖)
        + (∑ n ∈ Finset.Ico 1 N,
          |∫ u in σ (n - 1)..σ n, ‖Gker x h ((u : ℂ) + (n : ℂ) * I)‖|)
        + (∫ u in σ (N - 1)..c, ‖Gker x h ((u : ℂ) + (N : ℂ) * I)‖)

/-- Staircase contour deformation under RH. -/
theorem contourBoundSep (hRH : RiemannHypothesis) : ContourBoundSep := by
  intro x h c N σ hx hh hc hN hσ
  have hchalf : (1 : ℝ) / 2 < c := by linarith
  -- notation
  let A : ℕ → ℕ → ℂ := fun m k => ∫ u : ℝ in σ k..c, Gt x h ((u : ℂ) + (m : ℂ) * I)
  let V : ℕ → ℂ := fun n => ∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1), Gt x h ((σ n : ℂ) + (t : ℂ) * I)
  let Cn : ℕ → ℂ := fun n => ∫ u : ℝ in σ (n - 1)..σ n, Gt x h ((u : ℂ) + (n : ℂ) * I)
  -- the left side as a sum over unit intervals
  have h1 : (∫ t : ℝ in (0 : ℝ)..(N : ℝ), Gker x h ((c : ℂ) + (t : ℂ) * I))
      = ∫ t : ℝ in (0 : ℝ)..(N : ℝ), Gt x h ((c : ℂ) + (t : ℂ) * I) :=
    intervalIntegral.integral_congr (fun t _ => (Gt_eq x h (add_mul_I_ne_one' hc t)).symm)
  have h2 := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t : ℝ => Gt x h ((c : ℂ) + (t : ℂ) * I)) (μ := volume) (a := fun k : ℕ => (k : ℝ))
    (n := N) (fun k _ => intervalIntegrable_vert hRH hx hh hchalf _ _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h2
  -- Cauchy on each rectangle
  have hn : ∀ n : ℕ, I * (∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1), Gt x h ((c : ℂ) + (t : ℂ) * I))
      = I * V n + (A (n + 1) n - A n n) := by
    intro n
    have r := rect hRH hx hh (hσ n).1 (hσ n).2 (n : ℝ) ((n : ℝ) + 1)
    simp only [Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, smul_eq_mul] at r
    simp only [A, V, Nat.cast_add, Nat.cast_one]
    linear_combination r
  have hCn : ∀ n : ℕ, A n (n - 1) - A n n = Cn n := by
    intro n
    have := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_horiz hRH hx hh (hσ (n - 1)).1 (hσ n).1 (n : ℂ) (by simp))
      (intervalIntegrable_horiz hRH hx hh (hσ n).1 hchalf (n : ℂ) (by simp))
    simp only [A, Cn]
    linear_combination -this
  have hI : I * (∫ t : ℝ in (0 : ℝ)..(N : ℝ), Gt x h ((c : ℂ) + (t : ℂ) * I))
      = I * ∑ n ∈ Finset.range N, V n
        + (A N (N - 1) - A 0 0 + ∑ n ∈ Finset.Ico 1 N, Cn n) := by
    have e1 : ∑ n ∈ Finset.range N,
          I * (∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1), Gt x h ((c : ℂ) + (t : ℂ) * I))
        = ∑ n ∈ Finset.range N, (I * V n + (A (n + 1) n - A n n)) :=
      Finset.sum_congr rfl (fun n _ => hn n)
    have e2 : ∑ n ∈ Finset.Ico 1 N, (A n (n - 1) - A n n) = ∑ n ∈ Finset.Ico 1 N, Cn n :=
      Finset.sum_congr rfl (fun n _ => hCn n)
    rw [← h2, Finset.mul_sum, e1, Finset.sum_add_distrib, ← Finset.mul_sum, telescope A N hN, e2]
  have hII : I * I = -1 := Complex.I_mul_I
  have key : (∫ t : ℝ in (0 : ℝ)..(N : ℝ), Gker x h ((c : ℂ) + (t : ℂ) * I))
      = (∑ n ∈ Finset.range N, V n - I * (A N (N - 1) + ∑ n ∈ Finset.Ico 1 N, Cn n))
        + I * A 0 0 := by
    rw [h1]
    linear_combination (-I) * hI + ((∫ t : ℝ in (0 : ℝ)..(N : ℝ),
      Gt x h ((c : ℂ) + (t : ℂ) * I)) - ∑ n ∈ Finset.range N, V n) * hII
  -- the real axis contributes nothing to the real part
  have hA0 : (A 0 0).im = 0 := by
    have e : A 0 0 = ((∫ u : ℝ in σ 0..c, (Gt x h (u : ℂ)).re : ℝ) : ℂ) := by
      show (∫ u : ℝ in σ 0..c, Gt x h ((u : ℂ) + ((0 : ℕ) : ℂ) * I)) = _
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      show Gt x h ((u : ℂ) + ((0 : ℕ) : ℂ) * I) = ((Gt x h (u : ℂ)).re : ℂ)
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact Complex.ext (by simp) (by simp [Gt_ofReal_im hx hh u])
    rw [e, Complex.ofReal_im]
  -- bounds for the pieces
  have hV : ∀ n : ℕ, ‖V n‖ ≤ ∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1),
      ‖Gker x h ((σ n : ℂ) + (t : ℂ) * I)‖ := by
    intro n
    calc ‖V n‖ ≤ ∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1), ‖Gt x h ((σ n : ℂ) + (t : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = _ := vert_norm_congr x h (σ n) _ _
  have hC : ∀ n ∈ Finset.Ico 1 N, ‖Cn n‖ ≤
      |∫ u : ℝ in σ (n - 1)..σ n, ‖Gker x h ((u : ℂ) + (n : ℂ) * I)‖| := by
    intro n hnm
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hnm).1; omega
    have e : (∫ u : ℝ in σ (n - 1)..σ n, ‖Gt x h ((u : ℂ) + (n : ℂ) * I)‖)
        = ∫ u : ℝ in σ (n - 1)..σ n, ‖Gker x h ((u : ℂ) + (n : ℂ) * I)‖ :=
      intervalIntegral.integral_congr (fun u _ => by
        show ‖Gt x h ((u : ℂ) + (n : ℂ) * I)‖ = ‖Gker x h ((u : ℂ) + (n : ℂ) * I)‖
        rw [Gt_eq x h (add_mul_I_ne_one u hn0)])
    rw [← e]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  have hT : ‖A N (N - 1)‖ ≤ ∫ u : ℝ in σ (N - 1)..c, ‖Gker x h ((u : ℂ) + (N : ℂ) * I)‖ := by
    have hN0 : N ≠ 0 := by omega
    have e : (∫ u : ℝ in σ (N - 1)..c, ‖Gt x h ((u : ℂ) + (N : ℂ) * I)‖)
        = ∫ u : ℝ in σ (N - 1)..c, ‖Gker x h ((u : ℂ) + (N : ℂ) * I)‖ :=
      intervalIntegral.integral_congr (fun u _ => by
        show ‖Gt x h ((u : ℂ) + (N : ℂ) * I)‖ = ‖Gker x h ((u : ℂ) + (N : ℂ) * I)‖
        rw [Gt_eq x h (add_mul_I_ne_one u hN0)])
    rw [← e]
    exact intervalIntegral.norm_integral_le_integral_norm (hσ (N - 1)).2
  -- assemble
  have b1 : ‖∑ n ∈ Finset.range N, V n‖ ≤ ∑ n ∈ Finset.range N,
      ∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1), ‖Gker x h ((σ n : ℂ) + (t : ℂ) * I)‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => hV n))
  have b2 : ‖∑ n ∈ Finset.Ico 1 N, Cn n‖ ≤ ∑ n ∈ Finset.Ico 1 N,
      |∫ u : ℝ in σ (n - 1)..σ n, ‖Gker x h ((u : ℂ) + (n : ℂ) * I)‖| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hC)
  have b3 : ‖I * (A N (N - 1) + ∑ n ∈ Finset.Ico 1 N, Cn n)‖
      ≤ ‖A N (N - 1)‖ + ‖∑ n ∈ Finset.Ico 1 N, Cn n‖ := by
    rw [norm_mul, norm_I, one_mul]
    exact norm_add_le _ _
  have b4 : |(∫ t : ℝ in (0 : ℝ)..(N : ℝ), Gker x h ((c : ℂ) + (t : ℂ) * I)).re|
      ≤ ‖∑ n ∈ Finset.range N, V n - I * (A N (N - 1) + ∑ n ∈ Finset.Ico 1 N, Cn n)‖ := by
    rw [key, Complex.add_re, Complex.I_mul_re, hA0, neg_zero, add_zero]
    exact Complex.abs_re_le_norm _
  have b5 := norm_sub_le (∑ n ∈ Finset.range N, V n)
    (I * (A N (N - 1) + ∑ n ∈ Finset.Ico 1 N, Cn n))
  linarith

/-- `MertensSound.ContourBound`, which is the same statement as `ContourBoundSep`. -/
theorem contourBound (hRH : RiemannHypothesis) : MertensSound.ContourBound :=
  contourBoundSep hRH

end MertensSound.CD

#print axioms MertensSound.CD.contourBoundSep
#print axioms MertensSound.CD.contourBound
