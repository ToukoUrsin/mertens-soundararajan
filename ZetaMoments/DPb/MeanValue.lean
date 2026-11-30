/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# A mean value bound for finite exponential sums

`∫_a^b |∑ A_i e^{i λ_i t}|² dt ≤ (b-a) ∑ |A_i|² + 2 M (∑ |A_i|)²` when the frequencies are
`1/M`-separated.
-/

namespace ZetaMoments.DPb

open Complex MeasureTheory intervalIntegral Finset

lemma norm_exp_real_mul_I (θ t : ℝ) : ‖Complex.exp ((θ : ℂ) * t * I)‖ = 1 := by
  have : (θ : ℂ) * t * I = ((θ * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this]; exact Complex.norm_exp_ofReal_mul_I _

/-- the kernel integral, off the diagonal -/
lemma norm_integral_exp_le (θ a b : ℝ) (hθ : θ ≠ 0) :
    ‖∫ t in a..b, Complex.exp ((θ : ℂ) * t * I)‖ ≤ 2 / |θ| := by
  have hc : (θ : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hθ) I_ne_zero
  have h : ∫ t in a..b, Complex.exp ((θ : ℂ) * t * I)
      = (Complex.exp (((θ : ℂ) * I) * b) - Complex.exp (((θ : ℂ) * I) * a)) / ((θ : ℂ) * I) := by
    rw [← integral_exp_mul_complex hc]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show Complex.exp ((θ : ℂ) * t * I) = Complex.exp ((θ : ℂ) * I * t)
    congr 1; ring
  rw [h, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖Complex.exp (((θ : ℂ) * I) * b)‖ = 1 := by
    rw [show ((θ : ℂ) * I) * b = (θ : ℂ) * b * I by ring]; exact norm_exp_real_mul_I θ b
  have h2 : ‖Complex.exp (((θ : ℂ) * I) * a)‖ = 1 := by
    rw [show ((θ : ℂ) * I) * a = (θ : ℂ) * a * I by ring]; exact norm_exp_real_mul_I θ a
  rw [h1, h2]; norm_num

/-- the kernel integral, on the diagonal -/
lemma norm_integral_exp_zero (a b : ℝ) (hab : a ≤ b) :
    ‖∫ t in a..b, Complex.exp (((0 : ℝ) : ℂ) * t * I)‖ = b - a := by
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [intervalIntegral.integral_const]
  simp only [Complex.real_smul, mul_one]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

/-- Mean value bound for an exponential sum with `1/M`-separated frequencies. -/
theorem meanValue {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → ℂ) (lam : ι → ℝ)
    (M a b : ℝ) (hab : a ≤ b) (hM : 0 ≤ M)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ M * |lam i - lam j|) :
    ∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2
      ≤ (b - a) * ∑ i ∈ s, ‖A i‖ ^ 2 + 2 * M * (∑ i ∈ s, ‖A i‖) ^ 2 := by
  -- pointwise expansion
  have hpt : ∀ t : ℝ, ((‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ s, ∑ j ∈ s, A i * (starRingEnd ℂ) (A j) *
          Complex.exp (((lam i - lam j : ℝ) : ℂ) * t * I) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    rw [show A i * Complex.exp ((lam i : ℂ) * t * I) *
        ((starRingEnd ℂ) (A j) * Complex.exp ((lam j : ℂ) * t * -I))
        = A i * (starRingEnd ℂ) (A j) *
          (Complex.exp ((lam i : ℂ) * t * I) * Complex.exp ((lam j : ℂ) * t * -I)) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have hint : ((∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ s, ∑ j ∈ s, A i * (starRingEnd ℂ) (A j) *
          ∫ t in a..b, Complex.exp (((lam i - lam j : ℝ) : ℂ) * t * I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro j _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro i _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hJ : ∀ i ∈ s, ∀ j ∈ s,
      ‖∫ t in a..b, Complex.exp (((lam i - lam j : ℝ) : ℂ) * t * I)‖
        ≤ (if i = j then b - a else 0) + 2 * M := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      rw [sub_self, norm_integral_exp_zero a b hab]
      simp only [if_true]
      linarith
    · simp only [hij, if_false, zero_add]
      have h1 := hsep i hi j hj hij
      have hpos : 0 < |lam i - lam j| := by
        rcases (abs_nonneg (lam i - lam j)).lt_or_eq with h | h
        · exact h
        · rw [← h] at h1; norm_num at h1
      refine (norm_integral_exp_le _ a b (abs_pos.1 hpos)).trans ?_
      rw [div_le_iff₀ hpos]
      nlinarith
  calc ∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2
      ≤ ‖((∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ * ((if i = j then b - a else 0) + 2 * M) := by
        rw [hint]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (hJ i hi j hj) (by positivity)
    _ = (b - a) * ∑ i ∈ s, ‖A i‖ ^ 2 + 2 * M * (∑ i ∈ s, ‖A i‖) ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
          ← Finset.sum_mul]
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp only [hi, if_true]; ring
        · ring

end ZetaMoments.DPb
