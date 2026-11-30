/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import MertensSound.Basic

/-! Sanity lemmas for the definitions used in the statement. -/

namespace MertensSound

/-- `mertens` at a natural number is the usual partial sum. -/
lemma mertens_natCast (N : ℕ) :
    mertens (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
  simp [mertens]

/-- `mertens` only depends on `⌊x⌋`. -/
lemma mertens_eq_floor (x : ℝ) : mertens x = mertens (⌊x⌋₊ : ℝ) := by
  simp [mertens]

/-- `M(1) = 1`. -/
lemma mertens_one : mertens 1 = 1 := by
  simp [mertens]

/-- `M(2) = 0`. -/
lemma mertens_two : mertens 2 = 0 := by
  have h : mertens ((2 : ℕ) : ℝ) = 0 := by
    rw [mertens_natCast]
    have : Finset.Icc 1 2 = {1, 2} := by decide
    rw [this, Finset.sum_pair (by norm_num)]
    simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  simpa using h

/-- The trivial bound `|M(x)| ≤ x` (so the theorem is a genuine saving). -/
lemma abs_mertens_le (x : ℝ) (hx : 0 ≤ x) : |mertens x| ≤ x := by
  unfold mertens
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |((ArithmeticFunction.moebius n : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have := ArithmeticFunction.abs_moebius_le_one (n := n)
        exact_mod_cast this
    _ = ⌊x⌋₊ := by simp
    _ ≤ x := Nat.floor_le hx

end MertensSound
