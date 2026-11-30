/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.CD.Reg

/-!
# CD: Cauchy's theorem on rectangles for `Gt`, integrability, telescoping
-/

namespace MertensSound.CD

open Complex ZetaMoments MeasureTheory Set Filter Topology
open scoped Interval

theorem continuousOn_Gt (hRH : RiemannHypothesis) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ContinuousOn (Gt x h) {s : ℂ | 1 / 2 < s.re} :=
  (differentiableOn_Gt hRH hx hh).continuousOn

theorem intervalIntegrable_horiz (hRH : RiemannHypothesis) {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    {a b : ℝ} (ha : 1 / 2 < a) (hb : 1 / 2 < b) (m : ℂ) (hm : m.im = 0) :
    IntervalIntegrable (fun u : ℝ => Gt x h ((u : ℂ) + m * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine (continuousOn_Gt hRH hx hh).comp (by fun_prop) ?_
  intro u hu
  have h1 : min a b ≤ u := hu.1
  have h2 : 1 / 2 < min a b := lt_min ha hb
  show 1 / 2 < ((u : ℂ) + m * I).re
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one, hm]
  linarith

theorem intervalIntegrable_vert (hRH : RiemannHypothesis) {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    {a : ℝ} (ha : 1 / 2 < a) (p q : ℝ) :
    IntervalIntegrable (fun t : ℝ => Gt x h ((a : ℂ) + (t : ℂ) * I)) volume p q := by
  apply ContinuousOn.intervalIntegrable
  refine (continuousOn_Gt hRH hx hh).comp (by fun_prop) ?_
  intro t _
  show 1 / 2 < ((a : ℂ) + (t : ℂ) * I).re
  simpa using ha

/-- Cauchy's theorem for `Gt` on the rectangle `[a, c] × [p, q]`. -/
theorem rect (hRH : RiemannHypothesis) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {a c : ℝ}
    (ha : 1 / 2 < a) (hac : a ≤ c) (p q : ℝ) :
    (∫ u : ℝ in a..c, Gt x h ((u : ℂ) + (p : ℂ) * I))
        - (∫ u : ℝ in a..c, Gt x h ((u : ℂ) + (q : ℂ) * I))
        + I • (∫ t : ℝ in p..q, Gt x h ((c : ℂ) + (t : ℂ) * I))
        - I • (∫ t : ℝ in p..q, Gt x h ((a : ℂ) + (t : ℂ) * I)) = 0 := by
  have H : DifferentiableOn ℂ (Gt x h) ([[a, c]] ×ℂ [[p, q]]) := by
    refine (differentiableOn_Gt hRH hx hh).mono ?_
    intro s hs
    have h1 : s.re ∈ [[a, c]] := hs.1
    rw [uIcc_of_le hac] at h1
    exact lt_of_lt_of_le ha h1.1
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn (Gt x h) ⟨a, p⟩ ⟨c, q⟩ H

/-- Telescoping of the horizontal sides. -/
theorem telescope (A : ℕ → ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, (A (n + 1) n - A n n)
      = A N (N - 1) - A 0 0 + ∑ n ∈ Finset.Ico 1 N, (A n (n - 1) - A n n) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (show 1 ≤ M + 1 by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

theorem add_mul_I_ne_one (u : ℝ) {n : ℕ} (hn : n ≠ 0) : (u : ℂ) + (n : ℂ) * I ≠ 1 := by
  intro e
  have := congrArg Complex.im e
  simp at this
  exact hn this

theorem add_mul_I_ne_one' {c : ℝ} (hc : 1 < c) (t : ℝ) : (c : ℂ) + (t : ℂ) * I ≠ 1 := by
  intro e
  have := congrArg Complex.re e
  simp at this
  linarith

theorem add_mul_I_ne_one'' (a : ℝ) {t : ℝ} (ht : t ≠ 0) : (a : ℂ) + (t : ℂ) * I ≠ 1 := by
  intro e
  have := congrArg Complex.im e
  simp at this
  exact ht this

/-- `Gker` and `Gt` agree a.e. on vertical lines. -/
theorem vert_norm_congr (x h a p q : ℝ) :
    (∫ t : ℝ in p..q, ‖Gt x h ((a : ℂ) + (t : ℂ) * I)‖)
      = ∫ t : ℝ in p..q, ‖Gker x h ((a : ℂ) + (t : ℂ) * I)‖ := by
  have h0 : ∀ᵐ t : ℝ ∂volume, t ∈ ({0}ᶜ : Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton 0)
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Ι p q →
      ‖Gt x h ((a : ℂ) + (t : ℂ) * I)‖ = ‖Gker x h ((a : ℂ) + (t : ℂ) * I)‖ := by
    filter_upwards [h0] with t ht _
    rw [Gt_eq x h (add_mul_I_ne_one'' a ht)]
  exact intervalIntegral.integral_congr_ae hae

theorem vert_add_const (hRH : RiemannHypothesis) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {a : ℝ}
    (ha : 1 / 2 < a) (p K : ℝ) :
    (∫ t : ℝ in p..(p + 1), (‖Gker x h ((a : ℂ) + (t : ℂ) * I)‖ + K))
      = (∫ t : ℝ in p..(p + 1), ‖Gker x h ((a : ℂ) + (t : ℂ) * I)‖) + K := by
  have h0 : ∀ᵐ t : ℝ ∂volume, t ∈ ({0}ᶜ : Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton 0)
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Ι p (p + 1) →
      ‖Gker x h ((a : ℂ) + (t : ℂ) * I)‖ + K = ‖Gt x h ((a : ℂ) + (t : ℂ) * I)‖ + K := by
    filter_upwards [h0] with t ht _
    rw [Gt_eq x h (add_mul_I_ne_one'' a ht)]
  have e1 : (∫ t : ℝ in p..(p + 1), (‖Gker x h ((a : ℂ) + (t : ℂ) * I)‖ + K))
      = ∫ t : ℝ in p..(p + 1), (‖Gt x h ((a : ℂ) + (t : ℂ) * I)‖ + K) :=
    intervalIntegral.integral_congr_ae hae
  have e2 : (∫ t : ℝ in p..(p + 1), (‖Gt x h ((a : ℂ) + (t : ℂ) * I)‖ + K))
      = (∫ t : ℝ in p..(p + 1), ‖Gt x h ((a : ℂ) + (t : ℂ) * I)‖) + ∫ _t : ℝ in p..(p + 1), K :=
    intervalIntegral.integral_add (μ := volume)
      (f := fun t : ℝ => ‖Gt x h ((a : ℂ) + (t : ℂ) * I)‖) (g := fun _ : ℝ => K)
      (intervalIntegrable_vert hRH hx hh ha p (p + 1)).norm
      (continuous_const.intervalIntegrable _ _)
  have e3 : (∫ _t : ℝ in p..(p + 1), K) = K := by
    rw [intervalIntegral.integral_const]; simp
  rw [e1, e2, e3, vert_norm_congr]

/-- Adding a nonnegative constant inside each of the `N ≥ 1` unit integrals only increases. -/
theorem sum_vert_add_const (hRH : RiemannHypothesis) {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    (σ : ℕ → ℝ) (hσ : ∀ n, 1 / 2 < σ n) {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (hK : 0 ≤ K) :
    (∑ n ∈ Finset.range N, ∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1),
        ‖Gker x h ((σ n : ℂ) + (t : ℂ) * I)‖) + K
      ≤ ∑ n ∈ Finset.range N, ∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1),
        (‖Gker x h ((σ n : ℂ) + (t : ℂ) * I)‖ + K) := by
  have h1 : ∀ n ∈ Finset.range N, (∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1),
        (‖Gker x h ((σ n : ℂ) + (t : ℂ) * I)‖ + K))
      = (∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1), ‖Gker x h ((σ n : ℂ) + (t : ℂ) * I)‖) + K :=
    fun n _ => vert_add_const hRH hx hh (hσ n) (n : ℝ) K
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 := mul_le_mul_of_nonneg_right h2 hK
  linarith

end MertensSound.CD
