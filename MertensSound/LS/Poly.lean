/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.DPb.Sharp

/-!
# LS: Dirichlet polynomials over primes on the line, their derivative, and the power ‖A‖^(2k)
-/

namespace MertensSound.LS

open Complex

/-- A(t) = ∑_{p ∈ S} c(p) p^{-it}. -/
noncomputable def dp (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ S, c p * (p : ℂ) ^ (-((t : ℂ) * I))

lemma hasDerivAt_term (p : ℕ) (hp : 0 < p) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (p : ℂ) ^ (-((t : ℂ) * I)))
      ((-(I * (Real.log p : ℂ))) * (p : ℂ) ^ (-((t : ℂ) * I))) t := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : HasDerivAt (fun w : ℂ => -(w * I)) (-I) (t : ℂ) :=
    (hasDerivAt_mul_const I).neg
  have h2 := (h1.const_cpow (c := (p : ℂ)) (Or.inl hp0)).comp_ofReal
  convert h2 using 1
  rw [Complex.natCast_log]
  ring

/-- Coefficients of the derivative. -/
noncomputable def dcoef (c : ℕ → ℂ) (p : ℕ) : ℂ := c p * (-(I * (Real.log p : ℂ)))

lemma hasDerivAt_dp (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (dp S c) (dp S (dcoef c) t) t := by
  have h := HasDerivAt.fun_sum (u := S) (A := fun p (t : ℝ) => c p * (p : ℂ) ^ (-((t : ℂ) * I)))
    (A' := fun p => c p * ((-(I * (Real.log p : ℂ))) * (p : ℂ) ^ (-((t : ℂ) * I)))) (x := t)
    (fun p hp => (hasDerivAt_term p (hS p hp) t).const_mul (c p))
  have e : dp S (dcoef c) t
      = ∑ p ∈ S, c p * ((-(I * (Real.log p : ℂ))) * (p : ℂ) ^ (-((t : ℂ) * I))) := by
    unfold dp dcoef
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e]
  exact h

lemma continuous_dp (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (c : ℕ → ℂ) : Continuous (dp S c) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_dp S hS c t).continuousAt

/-- Scaling the coefficients. -/
lemma dp_smul (S : Finset ℕ) (c : ℕ → ℂ) (L : ℂ) (t : ℝ) :
    dp S (fun p => L * c p) t = L * dp S c t := by
  unfold dp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- elementary: x^{2k-1} z ≤ x^{2k} + z^{2k}. -/
lemma pow_mul_le (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (k : ℕ) (hk : 1 ≤ k) :
    (x ^ 2) ^ (k - 1) * (x * z) ≤ x ^ (2 * k) + z ^ (2 * k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have ex : x ^ (2 * (j + 1)) = (x ^ 2) ^ j * (x * x) := by ring
  have ez : z ^ (2 * (j + 1)) = (z ^ 2) ^ j * (z * z) := by ring
  have hx2 : 0 ≤ x ^ (2 * (j + 1)) := by positivity
  have hz2 : 0 ≤ z ^ (2 * (j + 1)) := by positivity
  rcases le_total x z with hxz | hzx
  · have : (x ^ 2) ^ j * (x * z) ≤ (z ^ 2) ^ j * (z * z) := by gcongr
    linarith
  · have : (x ^ 2) ^ j * (x * z) ≤ (x ^ 2) ^ j * (x * x) := by gcongr
    linarith

/-- The derivative of ‖A‖^(2k). -/
noncomputable def fder (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) (t : ℝ) : ℝ :=
  (k : ℝ) * (‖dp S c t‖ ^ 2) ^ (k - 1) * (2 * inner ℝ (dp S c t) (dp S (dcoef c) t))

lemma hasDerivAt_pow (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (c : ℕ → ℂ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t => ‖dp S c t‖ ^ (2 * k)) (fder S c k t) t := by
  have h := ((hasDerivAt_dp S hS c t).norm_sq).pow k
  have e : (fun t => ‖dp S c t‖ ^ (2 * k)) = fun t => (‖dp S c t‖ ^ 2) ^ k := by
    funext t; rw [pow_mul]
  rw [e]
  exact h

lemma continuous_fder (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (c : ℕ → ℂ) (k : ℕ) :
    Continuous (fder S c k) := by
  have h1 := continuous_dp S hS c
  have h2 := continuous_dp S hS (dcoef c)
  unfold fder
  exact (continuous_const.mul ((h1.norm.pow 2).pow (k - 1))).mul
    (continuous_const.mul (h1.inner h2))

lemma abs_fder_le (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) (t : ℝ) :
    |fder S c k t| ≤ 2 * (k : ℝ) * ((‖dp S c t‖ ^ 2) ^ (k - 1) *
      (‖dp S c t‖ * ‖dp S (dcoef c) t‖)) := by
  unfold fder
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖dp S c t‖ ^ 2) ^ (k - 1)), abs_two]
  have h := abs_real_inner_le_norm (dp S c t) (dp S (dcoef c) t)
  have h0 : (0 : ℝ) ≤ (k : ℝ) * (‖dp S c t‖ ^ 2) ^ (k - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h0]

/-- Derivative coefficients rescaled by 1/L. -/
noncomputable def bcoef (c : ℕ → ℂ) (L : ℝ) (p : ℕ) : ℂ :=
  c p * (-(I * ((Real.log p / L : ℝ) : ℂ)))

lemma dcoef_eq (c : ℕ → ℂ) (L : ℝ) (hL : L ≠ 0) (p : ℕ) :
    dcoef c p = (L : ℂ) * bcoef c L p := by
  have h : (L : ℂ) * ((Real.log p / L : ℝ) : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  unfold dcoef bcoef
  calc c p * (-(I * (Real.log p : ℂ)))
      = c p * (-(I * ((L : ℂ) * ((Real.log p / L : ℝ) : ℂ)))) := by rw [h]
    _ = (L : ℂ) * (c p * (-(I * ((Real.log p / L : ℝ) : ℂ)))) := by ring

lemma dp_dcoef (S : Finset ℕ) (c : ℕ → ℂ) (L : ℝ) (hL : L ≠ 0) (t : ℝ) :
    dp S (dcoef c) t = (L : ℂ) * dp S (bcoef c L) t := by
  have h : dcoef c = fun p => (L : ℂ) * bcoef c L p := funext (dcoef_eq c L hL)
  rw [h, dp_smul]

lemma norm_bcoef_le (c : ℕ → ℂ) (L : ℝ) (hL : 0 < L) (p : ℕ) (h0 : 0 ≤ Real.log p)
    (h1 : Real.log p ≤ L) : ‖bcoef c L p‖ ≤ ‖c p‖ := by
  have h2 : Real.log p / L ≤ 1 := (div_le_one hL).2 h1
  have h3 : 0 ≤ Real.log p / L := div_nonneg h0 hL.le
  unfold bcoef
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg h3]
  nlinarith [norm_nonneg (c p)]

/-- The derivative of ‖A‖^(2k) is at most 2 k L (‖A‖^(2k) + ‖B‖^(2k)), B = A'/L. -/
lemma abs_fder_le' (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) (hk : 1 ≤ k) (L : ℝ) (hL : 0 < L)
    (t : ℝ) :
    |fder S c k t| ≤ 2 * (k : ℝ) * L *
      (‖dp S c t‖ ^ (2 * k) + ‖dp S (bcoef c L) t‖ ^ (2 * k)) := by
  have h1 := abs_fder_le S c k t
  rw [dp_dcoef S c L hL.ne' t, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    at h1
  have h2 := pow_mul_le ‖dp S c t‖ ‖dp S (bcoef c L) t‖ (norm_nonneg _) (norm_nonneg _) k hk
  have e : (‖dp S c t‖ ^ 2) ^ (k - 1) * (‖dp S c t‖ * (L * ‖dp S (bcoef c L) t‖))
      = L * ((‖dp S c t‖ ^ 2) ^ (k - 1) * (‖dp S c t‖ * ‖dp S (bcoef c L) t‖)) := by ring
  rw [e] at h1
  calc |fder S c k t|
      ≤ 2 * (k : ℝ) * (L * ((‖dp S c t‖ ^ 2) ^ (k - 1) *
          (‖dp S c t‖ * ‖dp S (bcoef c L) t‖))) := h1
    _ ≤ 2 * (k : ℝ) * (L * (‖dp S c t‖ ^ (2 * k) + ‖dp S (bcoef c L) t‖ ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hL.le) (by positivity)
    _ = 2 * (k : ℝ) * L * (‖dp S c t‖ ^ (2 * k) + ‖dp S (bcoef c L) t‖ ^ (2 * k)) := by ring

/-- Moment bound on [T-2, 2T+2] (from DPb.Sharp). -/
lemma moment_le (T y : ℝ) (k : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (hT : 3 ≤ T) (hy : 2 ≤ y)
    (hyk : y ^ k ≤ T) (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) :
    ∫ t in (T - 2)..(2 * T + 2), ‖dp S c t‖ ^ (2 * k)
      ≤ 11 * T * Real.log T * ((k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k) := by
  have h := ZetaMoments.DPb.dirichletPolyMoment_sharp k y (T - 2) (2 * T + 2) S c
    (by linarith) hS
  have hlogT : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hyk1 : 1 ≤ y ^ k := one_le_pow₀ (by linarith)
  have hlog0 : 0 ≤ Real.log (y ^ k) := Real.log_nonneg hyk1
  have hlogle : Real.log (y ^ k) ≤ Real.log T := Real.log_le_log (by linarith) hyk
  have hE : 0 ≤ (k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by positivity
  have h1 : y ^ k * (1 + Real.log (y ^ k)) ≤ T * (1 + Real.log T) :=
    mul_le_mul hyk (by linarith) (by linarith) (by linarith)
  have hTl : T ≤ T * Real.log T := by nlinarith
  have e1 : T * (1 + Real.log T) = T + T * Real.log T := by ring
  rw [e1] at h1
  have h2 : (2 * T + 2 - (T - 2)) + 4 * (y ^ k * (1 + Real.log (y ^ k)))
      ≤ 11 * (T * Real.log T) := by linarith
  calc ∫ t in (T - 2)..(2 * T + 2), ‖dp S c t‖ ^ (2 * k)
      ≤ ((2 * T + 2 - (T - 2)) + 4 * y ^ k * (1 + Real.log (y ^ k))) * (k.factorial : ℝ)
          * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := h
    _ = ((2 * T + 2 - (T - 2)) + 4 * (y ^ k * (1 + Real.log (y ^ k))))
          * ((k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k) := by ring
    _ ≤ 11 * (T * Real.log T) * ((k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_right h2 hE
    _ = 11 * T * Real.log T * ((k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k) := by ring

end MertensSound.LS
