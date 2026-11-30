/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.Basic
import ZetaMoments.OSb.Triv

/-!
# TS: lower bounds for `Re ∑_k trivTerm s k`

`Re trivTerm s k = σ/(a(a+σ)) + t²/((a+σ)((a+σ)²+t²))`, `a = 2(k+1)`; both parts are `≥ 0` for `σ ≥ 0`,
and the second part is minorised by the telescoping differences of `ZetaMoments.OSb.H`.
Result: `Re ∑_k trivTerm s k ≥ (1/2) log|t| - (1/2) log(2+M)` for `0 ≤ σ ≤ M`, `|t| ≥ 1`.
-/

namespace MertensSound.TS

open ZetaMoments Complex ZetaMoments.OSb

lemma re_trivTerm_eq (s : ℂ) (k : ℕ) (hσ : 0 ≤ s.re) :
    (trivTerm s k).re = s.re / ((2 * ((k : ℝ) + 1)) * (2 * ((k : ℝ) + 1) + s.re))
      + s.im ^ 2 / ((2 * ((k : ℝ) + 1) + s.re) * ((2 * ((k : ℝ) + 1) + s.re) ^ 2 + s.im ^ 2)) := by
  rw [re_trivTerm]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * ((k : ℝ) + 1) := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < a + s.re := by linarith
  have hbt : 0 < (a + s.re) ^ 2 + s.im ^ 2 := by positivity
  field_simp
  ring

lemma re_trivTerm_nonneg (s : ℂ) (k : ℕ) (hσ : 0 ≤ s.re) : 0 ≤ (trivTerm s k).re := by
  rw [re_trivTerm_eq s k hσ]
  have ha0 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hb0 : 0 < 2 * ((k : ℝ) + 1) + s.re := by linarith
  exact add_nonneg (div_nonneg hσ (mul_pos ha0 hb0).le)
    (div_nonneg (sq_nonneg _) (mul_nonneg hb0.le (by positivity)))

/-- Mean value step, lower direction: the term at `x` is at least `H t x - H t (x + 2)`. -/
lemma step_ge (t x : ℝ) (hx : 0 < x) :
    H t x - H t (x + 2) ≤ t ^ 2 / (x * (x ^ 2 + t ^ 2)) := by
  have hab : x < x + 2 := by linarith
  have hd : ∀ y ∈ Set.Ioo x (x + 2),
      HasDerivAt (H t) (-(1 / 2) * (t ^ 2 / (y * (y ^ 2 + t ^ 2)))) y :=
    fun y hy => hasDerivAt_H t y (hx.trans hy.1)
  have hc : ContinuousOn (H t) (Set.Icc x (x + 2)) :=
    fun y hy => (hasDerivAt_H t y (hx.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hcI, hceq⟩ := exists_hasDerivAt_eq_slope (H t)
    (fun y => -(1 / 2) * (t ^ 2 / (y * (y ^ 2 + t ^ 2)))) hab hc hd
  have hc0 : 0 < c := hx.trans hcI.1
  have hval : H t x - H t (x + 2) = t ^ 2 / (c * (c ^ 2 + t ^ 2)) := by
    have h2 : x + 2 - x = 2 := by ring
    rw [h2] at hceq
    linarith
  rw [hval]
  have hxpos : 0 < x * (x ^ 2 + t ^ 2) := by positivity
  apply div_le_div_of_nonneg_left (sq_nonneg t) hxpos
  have hc2 : x ≤ c := hcI.1.le
  have h3 : x ^ 2 ≤ c ^ 2 := by nlinarith
  exact mul_le_mul hc2 (by linarith) (by positivity) hc0.le

lemma H_le (t x : ℝ) (hx : 0 < x) : H t x ≤ t ^ 2 / (4 * x ^ 2) := by
  unfold H
  have hx2 : 0 < x ^ 2 := by positivity
  have h1 : Real.log ((x ^ 2 + t ^ 2) / x ^ 2) ≤ (x ^ 2 + t ^ 2) / x ^ 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hx2.ne', Real.log_pow] at h1
  have h2 : (x ^ 2 + t ^ 2) / x ^ 2 - 1 = t ^ 2 / x ^ 2 := by
    rw [div_sub_one hx2.ne']
    congr 1
    ring
  have h3 : t ^ 2 / (4 * x ^ 2) = 1 / 4 * (t ^ 2 / x ^ 2) := by ring
  rw [h3]
  push_cast at h1
  linarith

lemma H_ge (t x : ℝ) (ht : 1 ≤ |t|) :
    1 / 2 * Real.log |t| - 1 / 2 * Real.log x ≤ H t x := by
  unfold H
  have ht2 : 1 ≤ t ^ 2 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  have h1 : Real.log (t ^ 2) ≤ Real.log (x ^ 2 + t ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith [sq_nonneg x])
  have h2 : Real.log (t ^ 2) = 2 * Real.log |t| := by
    rw [← sq_abs t, Real.log_pow]
    push_cast
    ring
  rw [h2] at h1
  linarith

/-- Partial sums, by telescoping. -/
lemma sum_re_trivTerm_ge (s : ℂ) (hσ : 0 ≤ s.re) (n : ℕ) :
    H s.im (2 + s.re) - H s.im (2 * ((n : ℝ) + 1) + s.re)
      ≤ ∑ k ∈ Finset.range n, (trivTerm s k).re := by
  induction n with
  | zero =>
    have e' : 2 * (((0 : ℕ) : ℝ) + 1) + s.re = 2 + s.re := by push_cast; ring
    rw [Finset.sum_range_zero, e', sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hb0 : 0 < 2 * ((n : ℝ) + 1) + s.re := by linarith
    have h1 := step_ge s.im (2 * ((n : ℝ) + 1) + s.re) hb0
    have h2 := re_trivTerm_eq s n hσ
    have h3 : 0 ≤ s.re / ((2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) + s.re)) :=
      div_nonneg hσ (by positivity)
    have e2 : 2 * ((n : ℝ) + 1) + s.re + 2 = 2 * (((n + 1 : ℕ) : ℝ) + 1) + s.re := by
      push_cast; ring
    rw [e2] at h1
    linarith

/-- `Re ∑_k trivTerm s k ≥ H t (2 + σ)`. -/
theorem re_tsum_trivTerm_ge_H (s : ℂ) (hσ : 0 ≤ s.re) (hsum : Summable (trivTerm s)) :
    H s.im (2 + s.re) ≤ (∑' k : ℕ, trivTerm s k).re := by
  have hs : HasSum (fun k => (trivTerm s k).re) (∑' k : ℕ, trivTerm s k).re :=
    Complex.hasSum_re hsum.hasSum
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (s.im ^ 2 / ε)
  have h1 := sum_re_trivTerm_ge s hσ n
  have h2 : ∑ k ∈ Finset.range n, (trivTerm s k).re ≤ (∑' k : ℕ, trivTerm s k).re :=
    sum_le_hasSum _ (fun k _ => re_trivTerm_nonneg s k hσ) hs
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * ((n : ℝ) + 1) + s.re := ⟨_, rfl⟩
  rw [← hb] at h1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb1 : (n : ℝ) + 1 ≤ b := by rw [hb]; linarith
  have hb0 : 0 < b := by linarith
  have h3 := H_le s.im b hb0
  have hpos : 0 < 4 * b ^ 2 := by positivity
  have h4 : s.im ^ 2 / (4 * b ^ 2) ≤ ε := by
    rw [div_le_iff₀ hpos]
    have hn' : s.im ^ 2 < n * ε := by rwa [div_lt_iff₀ hε] at hn
    have h5 : (n : ℝ) ≤ 4 * b ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 hε.le
    linarith
  linarith

/-- The lower half of the digamma-type estimate. -/
theorem re_tsum_trivTerm_ge (s : ℂ) (M : ℝ) (hσ : 0 ≤ s.re) (hM : s.re ≤ M) (ht : 1 ≤ |s.im|)
    (hsum : Summable (trivTerm s)) :
    1 / 2 * Real.log |s.im| - 1 / 2 * Real.log (2 + M) ≤ (∑' k : ℕ, trivTerm s k).re := by
  have h1 := re_tsum_trivTerm_ge_H s hσ hsum
  have h2 := H_ge s.im (2 + s.re) ht
  have h3 : Real.log (2 + s.re) ≤ Real.log (2 + M) := Real.log_le_log (by linarith) (by linarith)
  linarith

theorem re_tsum_trivTerm_nonneg (s : ℂ) (hσ : 0 ≤ s.re) (hsum : Summable (trivTerm s)) :
    0 ≤ (∑' k : ℕ, trivTerm s k).re := by
  rw [Complex.re_tsum hsum]
  exact tsum_nonneg fun k => re_trivTerm_nonneg s k hσ

end MertensSound.TS
