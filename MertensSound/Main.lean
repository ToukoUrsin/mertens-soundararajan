/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import MertensSound.Upstream
import MertensSound.FB.Main
import MertensSound.TS.Main
import MertensSound.LS.Main
import MertensSound.L10.Main
import MertensSound.TYb.Main
import MertensSound.AT.Main
import MertensSound.PE.Main
import MertensSound.CD.Main
import MertensSound.OPT.Main
import MertensSound.FS.Main

/-!
# Soundararajan's bound for the Mertens function (main theorem)

`M(x) ≪ √x exp((log x)^{1/2} (log log x)^14)` under the Riemann Hypothesis (RH), in two forms.
`soundararajanBound_of_riemannHypothesis` has RH as a hypothesis and uses no axiom beyond Lean's
three standard ones. `mertens_soundararajan` and `mertens_isBigO` have no hypothesis and take RH
from the axiom `riemannHypothesis` of `MertensSound/Upstream.lean`, the only axiom of the project.
-/

namespace MertensSound

/-- Soundararajan's bound (Theorem 1 of the paper), with RH as an explicit hypothesis. -/
theorem soundararajanBound_of_riemannHypothesis (hRH : RiemannHypothesis) : SoundararajanBound :=
  FS.final hRH (TS.lowerBoundCrude hRH)
    (TYb.typicalLower hRH (FB.fejerBound hRH) TS.twoSided TS.zeroDensity
      (L10.lowerLemma hRH TS.twoSided))
    (AT.atypicalCount LS.largeSieve) AT.allTypical PE.perronSmooth PE.kernelBound
    (CD.contourBound hRH) OPT.blockOpt

/-- **Soundararajan's theorem** (J. reine angew. Math. 631 (2009), Theorem 1), with RH taken from
the axiom `riemannHypothesis` (`MertensSound/Upstream.lean`):
`|∑_{n ≤ x} μ(n)| ≤ C √x exp((log x)^{1/2} (log log x)^14)` for all `x ≥ x₀`. -/
theorem mertens_soundararajan :
    ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
        C * Real.sqrt x * Real.exp (Real.log x ^ (1 / 2 : ℝ) * Real.log (Real.log x) ^ (14 : ℕ)) :=
  soundararajanBound_of_riemannHypothesis riemannHypothesis

/-- The same bound in `O`-notation (also from the axiom `riemannHypothesis`). -/
theorem mertens_isBigO :
    mertens =O[Filter.atTop] fun x : ℝ =>
      Real.sqrt x * Real.exp (Real.log x ^ (1 / 2 : ℝ) * Real.log (Real.log x) ^ (14 : ℕ)) := by
  obtain ⟨C, x₀, h⟩ := mertens_soundararajan
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
  have hnn : 0 ≤ Real.sqrt x * Real.exp (Real.log x ^ (1 / 2 : ℝ) * Real.log (Real.log x) ^ (14 : ℕ)) :=
    by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, ← mul_assoc]
  exact h x hx

end MertensSound

#print axioms MertensSound.soundararajanBound_of_riemannHypothesis
#print axioms MertensSound.mertens_soundararajan
#print axioms MertensSound.mertens_isBigO
