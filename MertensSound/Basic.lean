/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.Basic
import MertensSound.Statement

/-!
# Soundararajan's Mertens bound: shared definitions and milestone statements

Only definitions and `Prop`-valued milestone statements; no proofs. Each milestone is proved in its
own directory and `MertensSound/Main.lean` composes them.

Relation to the paper (K. Soundararajan, *Partial sums of the Möbius function*, arXiv:0705.0723):
the method is the paper's, the intermediate statements are not. `Typical` is not Definition 3,
`AllTypical` and `AtypicalCount` are variants of Proposition 4, `TypicalLower` is a variant of
Proposition 5 and `LowerLemma` has the shape of Lemma 10; the Perron formula uses another
smoothing. Only `SoundararajanBound` (`MertensSound/Statement.lean`) is a statement of the paper
(its Theorem 1). See README.md.

Zeros: `ZetaMoments.XiZero` (nontrivial zeros of ζ), multiplicity `ZetaMoments.xiMult`,
`ZetaMoments.zeroSumRe s = ∑_ρ m_ρ Re(1/(s-ρ))`, `ZetaMoments.soundPoly`.
-/

namespace MertensSound

open Complex ZetaMoments

/-! ## Definitions -/

/-- `D_y(c) = ∑_{n ≤ y} Λ(n) n^{-1/2-ic} (1 - log n / log y)`. -/
noncomputable def Dpoly (y c : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (c : ℂ) * I)) *
      ((1 - Real.log n / Real.log y : ℝ) : ℂ)

/-- Fejér kernel `(sin(u/2)/(u/2))²`. -/
noncomputable def fejer (u : ℝ) : ℝ := Real.sinc (u / 2) ^ 2

/-- Length `T^{1/V}` of the Dirichlet polynomials. -/
noncomputable def xlen (T V : ℝ) : ℝ := Real.exp (Real.log T / V)

/-- Slightly longer length `T^{(1+1/log V)/V}`. -/
noncomputable def ylen (T V : ℝ) : ℝ := Real.exp ((1 + 1 / Real.log V) * (Real.log T / V))

/-- `t` is `V`-typical of order `T`. This is not Definition 3 of Soundararajan's paper: the
bound `poly` for the short Dirichlet polynomial is asked at the one abscissa `1/2 + V / log T`
(the paper: for all `σ ≥ 1/2`), and the paper's two conditions on the number of zeros in short
windows are replaced by the bounds `shell` and `core` for the Dirichlet polynomial `Dpoly`, which
control Fejér-weighted zero counts through `FejerBound`. -/
structure Typical (T V t : ℝ) : Prop where
  poly : ‖soundPoly (xlen T V) (((1 / 2 + V / Real.log T : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 2 * V
  shell : ∀ c : ℝ, |c - t| ≤ 1 → ‖Dpoly (xlen T V) c‖ ≤ Real.log T / 10
  core : ‖Dpoly (ylen T V) t‖ ≤ Real.log T / (8 * Real.log V)

/-- Smoothed Perron kernel `((x+h)^{s+1} - x^{s+1}) / (h s (s+1))`. -/
noncomputable def wker (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

/-- The integrand `w(s)/ζ(s)`. -/
noncomputable def Gker (x h : ℝ) (s : ℂ) : ℂ := wker x h s / riemannZeta s

/-- Smoothing length `h = √x (log x)²`. -/
noncomputable def hlen (x : ℝ) : ℝ := Real.sqrt x * Real.log x ^ 2

/-- Abscissa `c = 1 + 1/log x`. -/
noncomputable def cline (x : ℝ) : ℝ := 1 + 1 / Real.log x

/-! ## Milestone statements -/

/-- (TS1) `Re ζ'/ζ(s) = F(s) - (1/2) log|t| + O(1)` in vertical strips. -/
def TwoSided : Prop :=
  ∀ σmax : ℝ, ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ σmax → 1 ≤ abs s.im → riemannZeta s ≠ 0 →
    abs ((logDeriv riemannZeta s).re - zeroSumRe s + 1 / 2 * Real.log (abs s.im)) ≤ C

/-- (TS2) `∑_ρ m_ρ / (1 + (t-γ)²) ≪ log(|t|+3)`. -/
def ZeroDensity : Prop :=
  ∃ C : ℝ, ∀ t : ℝ,
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) ∧
    ∑' ρ : XiZero, (xiMult ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2) ≤ C * Real.log (|t| + 3)

/-- (LB0) Crude lower bound for `|ζ|` to the right of the critical line (uses RH). -/
def LowerBoundCrude : Prop :=
  ∃ C : ℝ, ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
    -(C * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)))
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖

/-- (FB) Fejér-kernel zero count from the explicit formula on the critical line (uses RH). -/
def FejerBound : Prop :=
  ∃ C : ℝ, ∀ y c : ℝ, 2 ≤ y → 1 ≤ |c| → y ≤ c ^ 2 →
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * fejer (Real.log y * ((ρ : ℂ).im - c))) ∧
    ∑' ρ : XiZero, (xiMult ρ : ℝ) * fejer (Real.log y * ((ρ : ℂ).im - c))
      ≤ (Real.log |c| + C + 2 * ‖Dpoly y c‖) / Real.log y

/-- (LS) Discrete large sieve for powers of Dirichlet polynomials over primes at well-spaced
points (one point `τ n` within distance 2 of each integer `n ∈ [T, 2T]`). -/
def LargeSieve : Prop :=
  ∃ C : ℝ, ∀ (T y : ℝ) (k : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (τ : ℕ → ℝ) (N : Finset ℕ),
    3 ≤ T → 2 ≤ y → 1 ≤ k → y ^ k ≤ T → (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
    (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ |τ n - n| ≤ 2) →
    ∑ n ∈ N, ‖∑ p ∈ S, a p * (p : ℂ) ^ (-((τ n : ℂ) * I))‖ ^ (2 * k)
      ≤ C * T * Real.log T ^ 2 * (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k

/-- (L10) Lower bound for `log|ζ|` by a short Dirichlet polynomial and the zero sum (uses RH).
The shape of Lemma 10 of the paper, for `x ≤ t²` and with a constant `C` in place of `O(1)`. -/
def LowerLemma : Prop :=
  ∃ C : ℝ, ∀ x σ t : ℝ, 2 ≤ x → 1 / 2 < σ → σ ≤ 2 → 1 ≤ |t| → x ≤ t ^ 2 →
    (soundPoly x ((σ : ℂ) + (t : ℂ) * I)).re
        - (1 + x ^ (1 / 2 - σ) / ((σ - 1 / 2) * Real.log x))
            * zeroSumRe ((σ : ℂ) + (t : ℂ) * I) / Real.log x - C
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖

/-- (TY) Typical points have `|ζ|` not too small to the right of the critical line (uses RH).
A variant of Proposition 5 of the paper: one formula for both ranges of `σ`, with the extra term
`- a * log T`, and for `Typical` as defined above.
With `a = V'/log x`, `V' ≥ V`, `x ≥ T` the first term is `≥ -V log(log x / log T)`. -/
def TypicalLower : Prop :=
  ∃ C T₀ : ℝ, ∀ T V t a : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
    V ≤ Real.log T / Real.log (Real.log T) + 1 → T ≤ t → t ≤ 2 * T → Typical T V t →
    0 < a → a ≤ 1 →
    -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V) - C * V
        - a * Real.log T
      ≤ Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I)‖

/-- (AT) Few unit intervals `[n, n+1]`, `n ∈ [T, 2T]`, contain a point that is not `V`-typical.
A variant of the count in Proposition 4 of the paper: unit intervals instead of well-spaced points,
and an extra factor `(log T)^B`. -/
def AtypicalCount : Prop :=
  ∃ C B T₀ : ℝ, ∀ T V : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
    V ≤ Real.log T / Real.log (Real.log T) + 1 →
    ∀ S : Finset ℕ,
      (∀ n ∈ S, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ ∃ t : ℝ, (n : ℝ) ≤ t ∧ t ≤ n + 1 ∧ ¬ Typical T V t) →
      (S.card : ℝ) ≤ T * Real.log T ^ B *
        Real.exp (-(V * Real.log (V / Real.log (Real.log T))) + 2 * V * Real.log (Real.log V) + C * V)

/-- (AT') Every point is `V`-typical once `V ≥ log T / log log T` (the paper has this from
`(1/2 + o(1)) log T / log log T` on, for its own definition). -/
def AllTypical : Prop :=
  ∃ T₀ : ℝ, ∀ T V t : ℝ, T₀ ≤ T → Real.log T / Real.log (Real.log T) ≤ V →
    V ≤ Real.log T / Real.log (Real.log T) + 1 → Typical T V t

/-- (PE) Smoothed, truncated Perron formula for `M(x)` on the line `Re s = 1 + 1/log x`. -/
def PerronSmooth : Prop :=
  ∃ C : ℝ, ∀ (x : ℝ) (N : ℕ), 3 ≤ x → x ≤ (N : ℝ) →
    |mertens x - 1 / Real.pi *
        (∫ t in (0 : ℝ)..(N : ℝ), Gker x (hlen x) ((cline x : ℂ) + (t : ℂ) * I)).re|
      ≤ C * Real.sqrt x * Real.log x ^ 2

/-- (KB) Bounds for the kernel. -/
def KernelBound : Prop :=
  ∀ (x h : ℝ) (s : ℂ), 0 < x → 0 < h → 0 < s.re →
    ‖wker x h s‖ ≤ (x + h) ^ s.re / ‖s‖ ∧
    ‖wker x h s‖ ≤ 2 * (x + h) ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖)

/-- (CD) Staircase contour deformation (uses RH): the integral over `[c, c+iN]` is controlled by
the integrals over the vertical segments `σ n + i[n, n+1]`, the horizontal connectors at height
`n` between `σ (n-1)` and `σ n`, and the top segment. The segment on the real axis contributes
nothing to the real part. -/
def ContourBound : Prop :=
  ∀ (x h c : ℝ) (N : ℕ) (σ : ℕ → ℝ), 0 < x → 0 < h → 1 < c → 1 ≤ N →
    (∀ n, 1 / 2 < σ n ∧ σ n ≤ c) →
    |(∫ t in (0 : ℝ)..(N : ℝ), Gker x h ((c : ℂ) + (t : ℂ) * I)).re|
      ≤ (∑ n ∈ Finset.range N,
          ∫ t in (n : ℝ)..((n : ℝ) + 1), ‖Gker x h ((σ n : ℂ) + (t : ℂ) * I)‖)
        + (∑ n ∈ Finset.Ico 1 N,
          |∫ u in σ (n - 1)..σ n, ‖Gker x h ((u : ℂ) + (n : ℂ) * I)‖|)
        + (∫ u in σ (N - 1)..c, ‖Gker x h ((u : ℂ) + (N : ℂ) * I)‖)

/-- (OPT) The optimisation over `V`: (number of intervals that are bad at `V`) times
(size of `1/|ζ|` on intervals whose level is `V + 1`) is at most
`exp(√(log x) (log log x)^13)`. -/
def BlockOpt : Prop :=
  ∀ B C₁ C₂ : ℝ, ∃ x₁ : ℝ, ∀ x T V : ℝ, x₁ ≤ x → Real.exp (Real.sqrt (Real.log x)) ≤ T →
    T ≤ 2 * x ^ 2 → Real.log (Real.log T) ^ 2 ≤ V → V ≤ Real.log T / Real.log (Real.log T) + 1 →
    Real.log T ^ B *
        Real.exp (-(V * Real.log (V / Real.log (Real.log T))) + 2 * V * Real.log (Real.log V)
          + C₁ * V) *
        Real.exp ((V + 1) * max 0 (Real.log (Real.log x / Real.log T))
          + 3 * (V + 1) * Real.log (Real.log (V + 1)) + C₂ * (V + 1))
      ≤ Real.exp (Real.sqrt (Real.log x) * Real.log (Real.log x) ^ 13)

end MertensSound
