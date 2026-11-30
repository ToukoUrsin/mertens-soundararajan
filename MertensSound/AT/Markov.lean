/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.Basic
import MertensSound.Basic
import MertensSound.AT.DSplit

/-!
# AT: from the large sieve to a count of exceptional integers (Markov)
-/

namespace MertensSound.AT

open ZetaMoments

/-- The large sieve inequality with constant C. -/
def LSProp (C : ℝ) : Prop :=
  ∀ (T y : ℝ) (k : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (τ : ℕ → ℝ) (N : Finset ℕ),
    3 ≤ T → 2 ≤ y → 1 ≤ k → y ^ k ≤ T → (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
    (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ |τ n - n| ≤ 2) →
    ∑ n ∈ N, ‖∑ p ∈ S, a p * (p : ℂ) ^ (-((τ n : ℂ) * Complex.I))‖ ^ (2 * k)
      ≤ C * T * Real.log T ^ 2 * (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k

lemma ls_pos (h : MertensSound.LargeSieve) : ∃ C : ℝ, 1 ≤ C ∧ LSProp C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, le_max_right _ _, fun T y k S a τ N hT hy hk hyk hS hN => ?_⟩
  refine (hC T y k S a τ N hT hy hk hyk hS hN).trans ?_
  have hT0 : 0 ≤ T := by linarith
  have h0 : 0 ≤ T * Real.log T ^ 2 * (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k :=
    mul_nonneg (mul_nonneg (mul_nonneg hT0 (sq_nonneg _)) (Nat.cast_nonneg _))
      (pow_nonneg (Finset.sum_nonneg fun p _ => sq_nonneg _) _)
  have hmax : C ≤ max C 1 := le_max_left _ _
  calc C * T * Real.log T ^ 2 * (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k
      = C * (T * Real.log T ^ 2 * (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k) := by ring
    _ ≤ max C 1 * (T * Real.log T ^ 2 * (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_right hmax h0
    _ = _ := by ring

/-- Markov: the number of n with a large value of a prime Dirichlet polynomial near n. -/
lemma count_le {C : ℝ} (hC : 1 ≤ C) (hLS : LSProp C) {T y θ A : ℝ} {k : ℕ} (hT : 3 ≤ T)
    (hy : 2 ≤ y) (hk : 1 ≤ k) (hyk : y ^ k ≤ T) (a : ℕ → ℂ)
    (hA : ∑ p ∈ primesUpTo y, ‖a p‖ ^ 2 ≤ A) (hθ : 0 < θ) (N : Finset ℕ)
    (hN : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ ∃ τ : ℝ, |τ - n| ≤ 2 ∧
      θ ≤ ‖∑ p ∈ primesUpTo y, a p * (p : ℂ) ^ (-((τ : ℂ) * Complex.I))‖) :
    (N.card : ℝ) ≤ C * T * Real.log T ^ 2 * ((k : ℝ) * A / θ ^ 2) ^ k := by
  classical
  have hex : ∀ n ∈ N, ∃ τ : ℝ, |τ - n| ≤ 2 ∧
      θ ≤ ‖∑ p ∈ primesUpTo y, a p * (p : ℂ) ^ (-((τ : ℂ) * Complex.I))‖ :=
    fun n hn => (hN n hn).2.2
  choose! τ hτ using hex
  have hls := hLS T y k (primesUpTo y) a τ N hT hy hk hyk
    (fun p hp => (mem_primesUpTo (by linarith)).mp hp)
    (fun n hn => ⟨(hN n hn).1, (hN n hn).2.1, (hτ n hn).1⟩)
  have hsum : (N.card : ℝ) * θ ^ (2 * k)
      ≤ ∑ n ∈ N, ‖∑ p ∈ primesUpTo y, a p * (p : ℂ) ^ (-((τ n : ℂ) * Complex.I))‖ ^ (2 * k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n hn => pow_le_pow_left₀ hθ.le (hτ n hn).2 _
  have hA0 : 0 ≤ ∑ p ∈ primesUpTo y, ‖a p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hT0 : 0 ≤ T := by linarith
  have hfact : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hCT : 0 ≤ C * T * Real.log T ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hT0) (sq_nonneg _)
  have h2 : (N.card : ℝ) * θ ^ (2 * k) ≤ C * T * Real.log T ^ 2 * ((k : ℝ) ^ k * A ^ k) := by
    calc (N.card : ℝ) * θ ^ (2 * k)
        ≤ C * T * Real.log T ^ 2 * (k.factorial : ℝ)
            * (∑ p ∈ primesUpTo y, ‖a p‖ ^ 2) ^ k := hsum.trans hls
      _ = C * T * Real.log T ^ 2
            * ((k.factorial : ℝ) * (∑ p ∈ primesUpTo y, ‖a p‖ ^ 2) ^ k) := by ring
      _ ≤ C * T * Real.log T ^ 2 * ((k : ℝ) ^ k * A ^ k) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hfact (pow_le_pow_left₀ hA0 hA k) (pow_nonneg hA0 k)
              (pow_nonneg (Nat.cast_nonneg k) k)) hCT
  have hθk : 0 < θ ^ (2 * k) := pow_pos hθ _
  have e : ((k : ℝ) * A / θ ^ 2) ^ k = (k : ℝ) ^ k * A ^ k / θ ^ (2 * k) := by
    rw [div_pow, mul_pow, ← pow_mul]
  rw [e, ← mul_div_assoc, le_div_iff₀ hθk]
  exact h2

end MertensSound.AT
