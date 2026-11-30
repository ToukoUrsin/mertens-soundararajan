/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# Soundararajan's bound for the Mertens function: the statement

K. Soundararajan, *Partial sums of the Möbius function*, J. reine angew. Math. 631 (2009), 141–152
(arXiv:0705.0723), Theorem 1: assuming the Riemann Hypothesis,
`M(x) = ∑_{n ≤ x} μ(n) ≪ √x · exp((log x)^{1/2} (log log x)^{14})` for large `x`.

This file imports only Mathlib.
-/

namespace MertensSound

/-- The Mertens function `M(x) = ∑_{n ≤ x} μ(n)`. -/
noncomputable def mertens (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)

/-- Soundararajan's bound: `|M(x)| ≤ C √x exp((log x)^{1/2} (log log x)^{14})` for `x ≥ x₀`. -/
def SoundararajanBound : Prop :=
  ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    |mertens x| ≤
      C * Real.sqrt x * Real.exp (Real.log x ^ (1 / 2 : ℝ) * Real.log (Real.log x) ^ (14 : ℕ))

end MertensSound
