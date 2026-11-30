/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import MertensSound.TYb.Assemble

/-!
# TYb: `TypicalLower`

Route: a pointwise inequality dominating the Poisson kernel `u/(u²+d²)` by three
Fejér kernels (`kernel_main`), FejerBound at the centres `t` and `t + π/L`, LowerLemma at
`σ₀ = 1/2 + V/log T`, and two monotonicity arguments (`stepB`, `stepUp`) in `u`.
`ZeroDensity` is not needed.
-/

namespace MertensSound.TYb

open Complex ZetaMoments

set_option linter.unusedVariables false in
theorem typicalLower (hRH : RiemannHypothesis) (hFB : MertensSound.FejerBound)
    (hTS : MertensSound.TwoSided) (hZD : MertensSound.ZeroDensity)
    (hL10 : MertensSound.LowerLemma) : MertensSound.TypicalLower := by
  obtain ⟨CF, hF⟩ := hFB
  obtain ⟨CT, hT⟩ := hTS (3 / 2)
  obtain ⟨CL, hLL⟩ := hL10
  obtain ⟨T₀, hT₀⟩ := exists_good CF CT
  refine ⟨80 + |CL|, T₀, ?_⟩
  intro T V t a hTT hV1 hV2 hTt ht2 hty ha ha1
  exact typicalLower_aux hRH hF hT hLL (hT₀ T V hTT hV1 hV2) hTt ht2 hty ha ha1

#print axioms typicalLower

end MertensSound.TYb
