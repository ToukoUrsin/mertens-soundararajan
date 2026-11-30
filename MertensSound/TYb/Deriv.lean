/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import MertensSound.TYb.Sum
import ZetaMoments.LZa.Path

/-!
# TYb: monotonicity arguments along the horizontal segment `u ↦ 1/2 + u + i t`
-/

namespace MertensSound.TYb

open Complex ZetaMoments

/-- `log |ζ(1/2 + u + i t)|`. -/
noncomputable def lz (t u : ℝ) : ℝ := Real.log ‖riemannZeta (zpt t u)‖

lemma zpt_ne_one {t : ℝ} (ht : t ≠ 0) (u : ℝ) : zpt t u ≠ 1 := by
  intro h
  have h' := congrArg Complex.im h
  rw [zpt_im, Complex.one_im] at h'
  exact ht h'

lemma zeta_zpt_ne_zero (hRH : RiemannHypothesis) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    riemannZeta (zpt t u) ≠ 0 :=
  riemannZeta_ne_zero_of_half_lt_re hRH (by rw [zpt_re]; linarith)

lemma hasDerivAt_lz (hRH : RiemannHypothesis) {t u : ℝ} (ht : t ≠ 0) (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => lz t u) (logDeriv riemannZeta (zpt t u)).re u := by
  have h1 := hasDerivAt_log_norm_riemannZeta (1 / 2 + u) t (zpt_ne_one ht u)
    (zeta_zpt_ne_zero hRH t hu)
  exact HasDerivAt.comp_const_add (1 / 2) u h1

/-- Step B: if `Re ζ'/ζ ≤ V/u + c₂ u/(u²+r²) + c₃ u` on `[a, a₀]` then
`log|ζ|` cannot drop by more than the integral of the right side. -/
lemma stepB (hRH : RiemannHypothesis) {t a0 r V c2 c3 a : ℝ} (ht : t ≠ 0) (hr : 0 < r)
    (ha : 0 < a) (haa : a ≤ a0) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hF : ∀ u : ℝ, a ≤ u → u ≤ a0 →
      (logDeriv riemannZeta (zpt t u)).re ≤ V / u + c2 * (u / (u ^ 2 + r ^ 2)) + c3 * u) :
    lz t a0 - lz t a ≤ V * (Real.log a0 - Real.log a)
      + c2 / 2 * Real.log ((a0 ^ 2 + r ^ 2) / r ^ 2) + c3 * a0 ^ 2 / 2 := by
  have hd : ∀ u ∈ Set.Icc a a0, HasDerivAt
      (fun u : ℝ => V * Real.log u + c2 / 2 * Real.log (u ^ 2 + r ^ 2) + c3 * u ^ 2 / 2 - lz t u)
      (V / u + c2 * (u / (u ^ 2 + r ^ 2)) + c3 * u - (logDeriv riemannZeta (zpt t u)).re) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
    have h1 : HasDerivAt (fun u : ℝ => V * Real.log u) (V / u) u :=
      ((Real.hasDerivAt_log hu0.ne').const_mul V).congr_deriv (by ring)
    have hp : HasDerivAt (fun u : ℝ => u ^ 2 + r ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (r ^ 2)
    have hne : u ^ 2 + r ^ 2 ≠ 0 := by positivity
    have h2 : HasDerivAt (fun u : ℝ => c2 / 2 * Real.log (u ^ 2 + r ^ 2))
        (c2 * (u / (u ^ 2 + r ^ 2))) u :=
      ((hp.log hne).const_mul (c2 / 2)).congr_deriv (by ring)
    have hq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have h3 : HasDerivAt (fun u : ℝ => c3 * u ^ 2 / 2) (c3 * u) u :=
      ((hq.const_mul c3).div_const 2).congr_deriv (by ring)
    exact ((h1.add h2).add h3).sub (hasDerivAt_lz hRH ht hu0)
  have h0 : ∀ u ∈ Set.Icc a a0,
      0 ≤ V / u + c2 * (u / (u ^ 2 + r ^ 2)) + c3 * u - (logDeriv riemannZeta (zpt t u)).re :=
    fun u hu => sub_nonneg.2 (hF u hu.1 hu.2)
  have key := ZetaMoments.LZa.le_of_hasDerivAt_nonneg haa hd h0
  have hr2 : 0 < r ^ 2 := by positivity
  have hlog1 : Real.log (r ^ 2) ≤ Real.log (a ^ 2 + r ^ 2) :=
    Real.log_le_log hr2 (by nlinarith [sq_nonneg a])
  have hlog2 : Real.log ((a0 ^ 2 + r ^ 2) / r ^ 2)
      = Real.log (a0 ^ 2 + r ^ 2) - Real.log (r ^ 2) :=
    Real.log_div (by positivity) hr2.ne'
  have e1 := mul_le_mul_of_nonneg_left hlog1 (div_nonneg hc2 (by norm_num : (0 : ℝ) ≤ 2))
  have e2 : 0 ≤ c3 * a ^ 2 := mul_nonneg hc3 (sq_nonneg a)
  rw [hlog2]
  linarith

/-- To the right of `a₀`: a lower bound `Re ζ'/ζ ≥ -K` gives `log|ζ|` at most linear decay. -/
lemma stepUp (hRH : RiemannHypothesis) {t a0 a K : ℝ} (ht : t ≠ 0) (ha0 : 0 < a0) (haa : a0 ≤ a)
    (hF : ∀ u : ℝ, a0 ≤ u → u ≤ a → -K ≤ (logDeriv riemannZeta (zpt t u)).re) :
    lz t a0 - K * (a - a0) ≤ lz t a := by
  have hd : ∀ u ∈ Set.Icc a0 a, HasDerivAt (fun u : ℝ => lz t u + K * u)
      ((logDeriv riemannZeta (zpt t u)).re + K) u := by
    intro u hu
    have h2 : HasDerivAt (fun u : ℝ => K * u) K u := by
      simpa using (hasDerivAt_id u).const_mul K
    exact (hasDerivAt_lz hRH ht (lt_of_lt_of_le ha0 hu.1)).add h2
  have key := ZetaMoments.LZa.le_of_hasDerivAt_nonneg haa hd
    (fun u hu => by linarith [hF u hu.1 hu.2])
  linarith

/-- Consequences of `TwoSided` for large `t`. -/
lemma re_logDeriv_bounds (hRH : RiemannHypothesis) {CT T t u : ℝ}
    (hT : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ abs s.im → riemannZeta s ≠ 0 →
      abs ((logDeriv riemannZeta s).re - zeroSumRe s + 1 / 2 * Real.log (abs s.im)) ≤ CT)
    (hT1 : 1 ≤ T) (h5 : CT + 1 ≤ Real.log T / 2) (hTt : T ≤ t) (ht2 : t ≤ 2 * T)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    (logDeriv riemannZeta (zpt t u)).re ≤ zeroSumRe (zpt t u) ∧
      -Real.log T ≤ (logDeriv riemannZeta (zpt t u)).re := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have habs : |t| = t := abs_of_pos ht0
  have h := hT (zpt t u) (by rw [zpt_re]; linarith) (by rw [zpt_re]; linarith)
    (by rw [zpt_im, habs]; linarith) (zeta_zpt_ne_zero hRH t hu)
  rw [zpt_im, habs, abs_le] at h
  have hF0 : 0 ≤ zeroSumRe (zpt t u) := zeroSumRe_nonneg hRH (by rw [zpt_re]; linarith)
  have hl1 : Real.log T ≤ Real.log t := Real.log_le_log hT0 hTt
  have hl2 : Real.log t ≤ Real.log 2 + Real.log T := by
    rw [← Real.log_mul (by norm_num) hT0.ne']
    exact Real.log_le_log ht0 ht2
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  constructor
  · linarith [h.2]
  · linarith [h.1]

end MertensSound.TYb
