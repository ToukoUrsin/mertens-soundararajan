# Files from zeta-moments

The 29 Lean files in this directory are copied without change, on 2026-11-30, from the companion project
zeta-moments (Harper's and Soundararajan's moment bounds for ζ under RH). Copyright 2026 The zeta-moments
authors; licence: Apache License 2.0, as stated in each file's header. Paths and module names are unchanged.
They are the files that `MertensSound/` imports, with their own imports:

* `Basic.lean`, `ZeroBasics.lean`: the zeros of Riemann's ξ (`Complex.riemannXi` of PrimeNumberTheoremAnd) with
  their multiplicities, the sum over zeros `zeroSumRe`, the short Dirichlet polynomial `soundPoly`, basic facts on
  the nontrivial zeros. `Basic.lean` also holds definitions and statements of zeta-moments that `MertensSound/`
  does not use.
* `TK/` (`Xi`, `Hadamard`, `Toolkit`, `GammaFactor`): Hadamard's partial fractions for ξ′/ξ, the logarithmic
  derivative of the Gamma factor.
* `PFb/`, `DDa/`, `OSb/`: the partial fractions of ζ′/ζ over all zeros, their derivative, a one-sided bound for
  Re ζ′/ζ and the terms of the trivial zeros.
* `EFa/`: the smoothed explicit formula (Lemma 1 of Soundararajan's *Moments of the Riemann zeta function*).
* `LZa/` (`Limits`, `Path`, `Step2`): limits and monotonicity along horizontal segments σ + it.
* `DPb/`: moments of Dirichlet polynomials over primes (Lemma 3 of the same paper, and a sharper form).
* `MUb/`, `PI/`, `SP/`: upper bounds of Mertens' first and second theorems, reciprocals of primes in (y, y^M],
  the prime and prime-square parts of `soundPoly`.
