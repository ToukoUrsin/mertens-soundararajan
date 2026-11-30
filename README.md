# Soundararajan's bound for the Mertens function under the Riemann Hypothesis (Lean 4)

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No `sorry`. Licence: Apache-2.0.

The theorem is conditional on the Riemann Hypothesis (RH), which this project does not prove. It is given with RH
as an explicit hypothesis (Lean's three standard axioms only) and a second time without that hypothesis, depending
on one more axiom, `riemannHypothesis : RiemannHypothesis` (`MertensSound/Upstream.lean`).

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

Companion projects named in this README: [zeta-moments](https://github.com/ToukoUrsin/zeta-moments).

## The theorem in plain maths

Let μ be the Möbius function and M(x) = Σ_{n ≤ x} μ(n) the Mertens function. Assume RH. Then there are constants
C and x₀ with

    |M(x)| ≤ C · √x · exp( (log x)^{1/2} · (log log x)^{14} )      for all x ≥ x₀.

This is Theorem 1 of K. Soundararajan, *Partial sums of the Möbius function*, J. reine angew. Math. 631 (2009),
141–152, arXiv:0705.0723. The classical bound under RH (Landau, Titchmarsh) is √x · exp(C log x / log log x).

## Exact Lean statements

With RH as a hypothesis (`MertensSound/Main.lean`, namespace `MertensSound`); this is the form to use together
with any proof of `RiemannHypothesis`, and it depends on `propext`, `Classical.choice` and `Quot.sound` only:

```lean
theorem soundararajanBound_of_riemannHypothesis (hRH : RiemannHypothesis) : SoundararajanBound
```

where (`MertensSound/Statement.lean`, which imports only Mathlib)

```lean
noncomputable def mertens (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)

def SoundararajanBound : Prop :=
  ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    |mertens x| ≤
      C * Real.sqrt x * Real.exp (Real.log x ^ (1 / 2 : ℝ) * Real.log (Real.log x) ^ (14 : ℕ))
```

Without the hypothesis, RH taken from the axiom `riemannHypothesis`. This statement is written out with constants
of Lean core and Mathlib only:

```lean
theorem mertens_soundararajan :
    ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
        C * Real.sqrt x * Real.exp (Real.log x ^ (1 / 2 : ℝ) * Real.log (Real.log x) ^ (14 : ℕ))

theorem mertens_isBigO :
    mertens =O[Filter.atTop] fun x : ℝ =>
      Real.sqrt x * Real.exp (Real.log x ^ (1 / 2 : ℝ) * Real.log (Real.log x) ^ (14 : ℕ))
```

Reading notes: the sum is over the natural numbers 1 ≤ n ≤ ⌊x⌋; `(1 / 2 : ℝ)` is the real number 1/2 and the
power is the real power, so `Real.log x ^ (1 / 2 : ℝ)` is √(log x) for x ≥ 1; `^ (14 : ℕ)` is the 14th power.
`RiemannHypothesis` is Mathlib's definition:

```lean
def RiemannHypothesis : Prop :=
  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2
```

`MertensSound/Sanity.lean` checks the definition of `mertens`: `mertens_one` (M(1) = 1), `mertens_two`
(M(2) = 0), `abs_mertens_le` (|M(x)| ≤ x for x ≥ 0), `mertens_natCast`, `mertens_eq_floor`.

## What is assumed

`soundararajanBound_of_riemannHypothesis` assumes nothing beyond its hypothesis `hRH`.

`mertens_soundararajan` and `mertens_isBigO` use the one axiom of the project, in `MertensSound/Upstream.lean`:

    axiom riemannHypothesis : RiemannHypothesis        -- Mathlib's RiemannHypothesis

Its name and type are those of `theorem riemannHypothesis` in `grh/src/Main.lean` (and
`grh-compact/src/Main.lean`) of <https://github.com/lsernau/grh-lean> at commit `72fead10` (a Lean proof of RH
and of GRH for Dirichlet L-functions, based on Levent Alpöge's proof with Claude; that commit was still the head
of the repository on 2026-11-30). Here it is assumed, not imported.

What that theorem itself rests on: the repository states that its proof uses `propext`, `Classical.choice` and
`Quot.sound` only. We checked this for the `grh-compact` edition by a clean build of it at that commit on
2026-11-30 (Lean 4.35.0, Mathlib `56a00585` from its cache): `Build completed successfully (9843 jobs).`, and
`#print axioms riemannHypothesis` in that build gives `[propext, Classical.choice, Quot.sound]`. We did not build
the longer `grh/` edition and ran no kernel replay on grh-lean.

Version difference: grh-lean is on Lean 4.35.0 and Mathlib `56a00585` (13 Oct 2026); this project is on Lean
4.36.0 and Mathlib `fc4f59e5` (16 Nov 2026). The link between the two is therefore by statement, not by build:
the axiom cannot be replaced by an import of grh-lean as the two stand. Mathlib's file
`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`, which declares `RiemannHypothesis` and `riemannZeta`, is the same
file at both revisions; in the files that define the Hurwitz zeta function behind `riemannZeta` we found changes
in proofs only (three lines), but we did not compare every Mathlib file that `riemannZeta` depends on. To combine
this project with a proof of `RiemannHypothesis` at this project's revision, use
`soundararajanBound_of_riemannHypothesis`, which does not depend on the axiom.

Not used here: GRH for Dirichlet L-functions and the other theorems of grh-lean, and
<https://github.com/AxiomMath/erh-totally-real>. The latter (commit `c578e9b1`) is on this project's Lean and
Mathlib revisions and contains `New.grh`, GRH for Dirichlet L-functions in half-plane form, but no statement of
type `RiemannHypothesis`; its main theorems on totally real and CM fields assume three published theorems as
axioms, declared in its `external.lean` (Yuan–Zhang, the averaged Colmez formula; Dasgupta–Kakde, Brumer–Stark;
Dasgupta–Kakde–Silliman–Wang, Brumer–Stark over ℤ). We did not build it.

Where RH enters the proof: the Fejér-kernel zero count (`FB`), the lower bounds for |ζ| (`TS.lowerBoundCrude`,
`L10`, `TYb`), the contour deformation (`CD`: 1/ζ is holomorphic to the right of the critical line) and the final
assembly (`FS`). The other parts (`TS.twoSided`, `TS.zeroDensity`, `LS`, `AT`, `PE`, `OPT`) are unconditional.

## Relation to the paper

**Only Theorem 1 is the paper's statement.** The proof follows Soundararajan's method (a Perron formula, a
staircase contour through "V-typical" ordinates, a count of atypical ordinates, an optimisation over V), but the
intermediate statements are variants of the paper's, with simpler analytic inputs. It is not a line-by-line
formalisation of the paper.

| Paper | Here (`MertensSound/Basic.lean`) | Relation |
|---|---|---|
| Theorem 1 | `SoundararajanBound`, `mertens_soundararajan` | The same statement: exponent 14, constants first, then all large x. |
| Definition 3, V-typical: (i) a short Dirichlet polynomial is at most 2V for all σ ≥ 1/2; (ii), (iii) bounds for the number of zeros in two kinds of short windows | `Typical T V t`: the same polynomial is at most 2V at the one abscissa 1/2 + V/log T; two bounds for the Dirichlet polynomial `Dpoly` near t | A different definition. The zero-count conditions are replaced by bounds on a Dirichlet polynomial, which control Fejér-weighted zero counts (`FejerBound`). |
| Proposition 4: all t are V-typical for V ≥ (1/2 + o(1)) log T / log log T; the well-spaced atypical points number ≪ T exp(−V log(V/log log T) + 4V log log V) | `AllTypical`: all t are typical for log T/log log T ≤ V ≤ log T/log log T + 1. `AtypicalCount`: the unit intervals [n, n+1], n ∈ [T, 2T], that hold an atypical point number at most T (log T)^B exp(−V log(V/log log T) + 2V log log V + C·V) | A variant: unit intervals in place of spaced points, an extra factor (log T)^B, top level at log T/log log T in place of half of it. |
| Proposition 5: lower bounds for log\|ζ(σ + it)\| at V-typical t, in two ranges of σ | `TypicalLower`: log\|ζ(1/2 + a + it)\| ≥ −V·max(0, log(V/(a log T))) − 3V log log V − C·V − a·log T for 0 < a ≤ 1 | A variant: one formula for both ranges, with the extra term −a·log T, for the other notion of typical. |
| Lemma 10 | `LowerLemma` | The same shape, for x ≤ t², with a constant C in place of O(1). |
| §5: Perron's formula, the contour, the sum over V | `PerronSmooth`, `ContourBound`, `BlockOpt`, `FS.final` | Another smoothing: kernel ((x+h)^{s+1} − x^{s+1})/(h s (s+1)) with h = √x (log x)². |
| Theorem 2 (clustered zeros) | not formalised | |

## How it is proved

Module tags are directories of `MertensSound/`; the statements of the parts are in `MertensSound/Basic.lean` and
`MertensSound/Main.lean` composes their proofs.

- **FB** Fejér-kernel zero count from the smoothed explicit formula on the critical line (in place of Selberg's
  majorants and the Guinand–Weil formula).
- **TS** two-sided Re ζ′/ζ = F − ½ log|t| + O(1), zero density in unit windows, a crude lower bound for |ζ|.
- **L10** lower bound for log|ζ| by a short Dirichlet polynomial and the zero sum.
- **LS** discrete large sieve for powers of Dirichlet polynomials over primes at well-spaced points.
- **TYb** typical ordinates have |ζ| not too small to the right of the line (`TypicalLower`).
- **AT** few unit intervals contain an atypical point; every point is typical at V ≈ log T / log log T.
- **PE** smoothed, truncated Perron formula, by Mellin inversion.
- **CD** staircase contour deformation (Cauchy's theorem on rectangles).
- **OPT** the optimisation over V (`BlockOpt`, with (log log x)^13); **FS** the final assembly.

From the companion project zeta-moments (`ZetaMoments/`): the zeros of ξ, Hadamard's partial fractions for ζ′/ζ,
the smoothed explicit formula (Lemma 1 of Soundararajan's *Moments of the Riemann zeta function*), moments of
Dirichlet polynomials over primes (Lemma 3 there), Mertens-type prime sums. From PrimeNumberTheoremAnd
(`PrimeNumberTheoremAnd/`): Hadamard factorisation, Riemann's ξ, Stirling bounds, the digamma series.

## What is new

As far as we could find on 2026-11-30 (GitHub repository and code search, google-deepmind/formal-conjectures,
Mathlib and PrimeNumberTheoremAnd pull requests, web search for arXiv, the Lean Zulip and X):

**Not found in any proof assistant; this appears to be first:**

* Soundararajan's bound M(x) ≪ √x exp((log x)^{1/2} (log log x)^{14}) under RH. We found no formalisation of it,
  of the Balazard–de Roton sharpening or of the Maier–Montgomery bound.

**Not first; in Lean elsewhere:**

* RH itself: lsernau/grh-lean (see "What is assumed"). This project adds nothing to it.
* Weaker bounds for M(x) under RH. senamakel/mertens-rh (GPL-3.0; also in senamakel/conjectures-lean) proves
  |M(x)| ≤ √x · exp(25 log x / log log x) and M(x) = O(x^{1/2+ε}); its `Statement3.lean` names Soundararajan's
  bound as stronger and out of scope. ChironTheCentaur/rh-lab-public (Apache-2.0) proves
  M(n) = O(√n · exp(A log n / log log n)) under RH (`LandauMertensRH.lean`) and RH ⇔ M(x) = O(x^{1/2+ε})
  (`MertensRH.lean`). So "RH implies a bound for M(x)" and the consequence M(x) = O(x^{1/2+ε}) are not new; the
  strength of the bound is.
* The converse direction (a bound for M(x) implies RH): Mathlib pull request #46101 (closed).
* The statement of the Mertens conjecture (which is false): google-deepmind/formal-conjectures pull request #8202.
* The analytic inputs taken from zeta-moments and PrimeNumberTheoremAnd (previous section) are not this project's.

**Gaps in the search.** X and the Lean Zulip were reached through web search only. Private repositories and
unpushed work are invisible, and GitHub code search covers default branches only. Other groups publish in this
area daily, so this list can be out of date after 2026-11-30.

## Verification

Clean build of this tree on 2026-11-30: a fresh copy on a fresh machine, no `.lake` directory, a new install of
the toolchain, Mathlib's compiled files from its cache (1 min 37 s), then 3 min 31 s for the build:

    lake exe cache get && lake build

Result: `Build completed successfully (18548 jobs).`, exit code 0, no errors, with
`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
Warnings only: Mathlib's hint about the module system, 11 deprecated lemma or tactic names, one unused variable
name, three unused section variables; no warning about `sorry`. The build prints 37 `#print axioms` lines: 35
show `[propext, Classical.choice, Quot.sound]` and 2 show `riemannHypothesis` as well. `MertensSound/Main.lean`
ends with `#print axioms` for its three theorems; the build printed:

    info: MertensSound/Main.lean:59:0: 'MertensSound.soundararajanBound_of_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: MertensSound/Main.lean:60:0: 'MertensSound.mertens_soundararajan' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]
    info: MertensSound/Main.lean:61:0: 'MertensSound.mertens_isBigO' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]

and for the parts of the proof (all of `MertensSound.FS.final`, `TS.twoSided`, `TS.zeroDensity`,
`TS.lowerBoundCrude`, `FB.fejerBound`, `L10.lowerLemma`, `LS.largeSieve`, `TYb.typicalLower`,
`AT.atypicalCount`, `AT.allTypical`, `PE.kernelBound`, `PE.perronSmooth`, `CD.contourBound`, `OPT.blockOpt`):
`[propext, Classical.choice, Quot.sound]`.

Kernel replay on that build, with `leanchecker` of the Lean toolchain, one module per process
(`lake env leanchecker <Module>`): the kernel re-checks the constants of the module on top of its imports. All
149 modules pass. 146 pass by name (exit code 0). `leanchecker` crashes (exit code 139, a segmentation fault, not
a kernel error) when the name given is also a prefix of other module names, which is the case for `MertensSound`,
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ExpPoly` and
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization`; for these three the same file (same
SHA-256) was built under a fresh module name and replayed: exit code 0. (`MertensSound.lean` consists of two
imports.) Control: a module with a theorem of type `False` and value `True.intro`, added with the kernel check
switched off (`debug.skipKernelTC`), builds, and `leanchecker` rejects it (exit code 1,
"(kernel) declaration type mismatch"); the same construction with type `True` passes. Mathlib itself was not
replayed.

Also checked on this tree: the only `axiom` declaration in the 149 Lean files is the one in
`MertensSound/Upstream.lean`. The files do not contain the words `sorry`, `admit`, `native_decide`,
`implemented_by`, `unsafe`, `opaque` or `extern`. `MertensSound/` and `ZetaMoments/` declare one tactic macro
(`fsr`, a combination of `field_simp` and `ring`, in `MertensSound/TYb/Kernel.lean`), no `elab`, `syntax` or
`notation`, and two instances (`Countable XiZero`, `DecidablePred IsPrimeSq`); there is one
`open Classical in` (for the definition `level` in `MertensSound/FS/Defs.lean`) and one `set_option`,
`linter.unusedVariables false` for one theorem in `MertensSound/TYb/Main.lean`. `lakefile.toml` sets
`autoImplicit = false`.

## Limits

* RH is a hypothesis or an axiom here. The proof of RH in lsernau/grh-lean is not imported and is on other Lean
  and Mathlib versions (see "What is assumed").
* The constants C and x₀ are existential, as in the paper, and are not computed. The statement is asymptotic:
  even with C = 1 its right side exceeds the trivial bound x until log log x is about 140.
* Only Theorem 1 of the paper is proved as stated. Its Definition 3 and Propositions 4 and 5 are replaced by
  variants (see "Relation to the paper"); Theorem 2 is not formalised.
* The sharper exponent of Balazard and de Roton ((log log x)^{5/2+ε} in place of 14, arXiv:0810.3587) is not
  formalised.
* The kernel replay covers this tree's modules and not Mathlib, which is taken from its official cache
  (`leanchecker --fresh` was not run).

## Layout

149 Lean files: 58 of this project (`MertensSound.lean` and 57 under `MertensSound/`, about 7,700 lines), 29 of
zeta-moments (about 4,100 lines) and 62 of PrimeNumberTheoremAnd (about 15,200 lines).

* `MertensSound/Main.lean`: the theorems. `MertensSound/Statement.lean`: the statement (imports only Mathlib).
  `MertensSound/Upstream.lean`: the axiom. `MertensSound/Basic.lean`: definitions and the statements of the parts.
  `MertensSound/Sanity.lean`: checks of the definition. `MertensSound.lean` imports `Main` and `Sanity`.
* `MertensSound/<TAG>/`: one directory per part of the proof, with the tags of "How it is proved".
* `ZetaMoments/`: 29 files of the companion project zeta-moments, unchanged (see `ZetaMoments/README.md`).
* `PrimeNumberTheoremAnd/`: 62 files of PrimeNumberTheoremAnd, unchanged (see
  `PrimeNumberTheoremAnd/README.md`).

## Licence

Apache License 2.0, see `LICENSE` and `NOTICE`. Copyright 2026 Touko Ursin.

The only Lake dependency is Mathlib (Apache-2.0). `MertensSound/` was written for this project. Included from
elsewhere, unchanged and under Apache-2.0:

* `PrimeNumberTheoremAnd/`: 62 files of <https://github.com/AlexKontorovich/PrimeNumberTheoremAnd> at commit
  `471f10c8`, with its licence file.
* `ZetaMoments/`: 29 files of the companion project zeta-moments (Copyright 2026 Touko Ursin), as
  copied on 2026-11-30.

The name and type of the axiom come from lsernau/grh-lean (Apache-2.0, Copyright 2026 Anthropic, PBC). `NOTICE`
gives commits and what was changed.
