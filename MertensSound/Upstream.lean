/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.

The name and the type of the declaration below are taken from `theorem riemannHypothesis` in
grh/src/Main.lean of https://github.com/lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207 (Copyright 2026 Anthropic, PBC; Apache License,
Version 2.0). Changed on 2026-11-30: the keyword `theorem` is replaced by `axiom` and the proof
is left out. See NOTICE.
-/
import Mathlib

/-!
# The Riemann Hypothesis, assumed as an axiom

grh/src/Main.lean of lsernau/grh-lean (and grh-compact/src/Main.lean there) has

    theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh

Here the same name and type are declared as an axiom. That proof is not imported: it is on other
Lean and Mathlib versions than this project (see README.md, "What is assumed").
`RiemannHypothesis` is Mathlib's definition. This is the only axiom of the project;
`MertensSound.soundararajanBound_of_riemannHypothesis` does not depend on it.
-/

axiom riemannHypothesis : RiemannHypothesis
