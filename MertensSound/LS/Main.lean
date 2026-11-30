/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.DPb.Sharp
import MertensSound.Basic
import MertensSound.LS.Sobolev
import MertensSound.LS.Poly

/-!
# LS: the discrete large sieve for powers of Dirichlet polynomials over primes

With A(t) = ∑_{p ∈ S} a(p) p^{-it} and f = ‖A‖^(2k): for u ∈ [n-2, n+2],
f(u) ≤ (1/4) ∫ f + ∫ |f'| over that window; the windows have overlap 4; and
|f'| ≤ 2 k L (‖A‖^(2k) + ‖A'/L‖^(2k)), L = log y, k L ≤ log T. Both moments are bounded by
ZetaMoments.DPb.dirichletPolyMoment_sharp.
-/

namespace MertensSound.LS

open Complex MeasureTheory intervalIntegral

theorem largeSieve : MertensSound.LargeSieve := by
  refine ⟨187, ?_⟩
  intro T y k S a τ N hT hy hk hyk hS hN
  show ∑ n ∈ N, ‖dp S a (τ n)‖ ^ (2 * k)
    ≤ 187 * T * Real.log T ^ 2 * (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k
  have hSpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hLpos : 0 < Real.log y := Real.log_pos (by linarith)
  have hcA := continuous_dp S hSpos a
  have hcB := continuous_dp S hSpos (bcoef a (Real.log y))
  have hGc : Continuous (fun t : ℝ => 2 * (k : ℝ) * Real.log y *
      (‖dp S a t‖ ^ (2 * k) + ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k))) :=
    continuous_const.mul ((hcA.norm.pow _).add (hcB.norm.pow _))
  have key := sum_points_le (fun t => ‖dp S a t‖ ^ (2 * k)) (fder S a k)
    (fun t : ℝ => 2 * (k : ℝ) * Real.log y *
      (‖dp S a t‖ ^ (2 * k) + ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k)))
    (fun t => hasDerivAt_pow S hSpos a k t) (continuous_fder S hSpos a k) hGc
    (fun t => abs_fder_le' S a k hk (Real.log y) hLpos t) (fun t => by positivity)
    T (by linarith) N τ hN
  beta_reduce at key
  have hint : ∫ t in (T - 2)..(2 * T + 2), 2 * (k : ℝ) * Real.log y *
        (‖dp S a t‖ ^ (2 * k) + ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k))
      = 2 * (k : ℝ) * Real.log y * ((∫ t in (T - 2)..(2 * T + 2), ‖dp S a t‖ ^ (2 * k))
          + ∫ t in (T - 2)..(2 * T + 2), ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k)) := by
    have iA : IntervalIntegrable (fun t : ℝ => ‖dp S a t‖ ^ (2 * k)) volume
        (T - 2) (2 * T + 2) := (hcA.norm.pow _).intervalIntegrable _ _
    have iB : IntervalIntegrable (fun t : ℝ => ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k)) volume
        (T - 2) (2 * T + 2) := (hcB.norm.pow _).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iA iB]
  rw [hint] at key
  -- the two moments
  have hbsum : ∑ p ∈ S, ‖bcoef a (Real.log y) p‖ ^ 2 ≤ ∑ p ∈ S, ‖a p‖ ^ 2 := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpp, hpy⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_bcoef_le a (Real.log y) hLpos p (Real.log_nonneg hp1)
        (Real.log_le_log (by linarith) hpy)) 2
  have hlogT : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h11 : 0 ≤ 11 * T * Real.log T := by
    have : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (by linarith)
    linarith
  have hMa := moment_le T y k S a hT hy hyk hS
  have hMb : ∫ t in (T - 2)..(2 * T + 2), ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k)
      ≤ 11 * T * Real.log T * ((k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k) :=
    (moment_le T y k S (bcoef a (Real.log y)) hT hy hyk hS).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hbsum k)
          (Nat.cast_nonneg _)) h11)
  have hM0 : 0 ≤ 11 * T * Real.log T * ((k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k) :=
    mul_nonneg h11 (by positivity)
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = 11 * T * Real.log T * ((k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k) := ⟨_, rfl⟩
  rw [← hM] at hMa hMb hM0
  have hIa0 : 0 ≤ ∫ t in (T - 2)..(2 * T + 2), ‖dp S a t‖ ^ (2 * k) :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
  have hIb0 : 0 ≤ ∫ t in (T - 2)..(2 * T + 2), ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k) :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
  have hkL : (k : ℝ) * Real.log y ≤ Real.log T := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hyk
  have hkL0 : 0 ≤ (k : ℝ) * Real.log y := mul_nonneg (Nat.cast_nonneg _) hLpos.le
  have s1 : (k : ℝ) * Real.log y * ((∫ t in (T - 2)..(2 * T + 2), ‖dp S a t‖ ^ (2 * k))
      + ∫ t in (T - 2)..(2 * T + 2), ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k))
      ≤ Real.log T * (2 * M) :=
    mul_le_mul hkL (by linarith) (by linarith) (by linarith)
  have s2 : M ≤ Real.log T * M := by nlinarith
  calc ∑ n ∈ N, ‖dp S a (τ n)‖ ^ (2 * k)
      ≤ (∫ t in (T - 2)..(2 * T + 2), ‖dp S a t‖ ^ (2 * k))
        + 4 * (2 * (k : ℝ) * Real.log y * ((∫ t in (T - 2)..(2 * T + 2), ‖dp S a t‖ ^ (2 * k))
          + ∫ t in (T - 2)..(2 * T + 2), ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k))) := key
    _ = (∫ t in (T - 2)..(2 * T + 2), ‖dp S a t‖ ^ (2 * k))
        + 8 * ((k : ℝ) * Real.log y * ((∫ t in (T - 2)..(2 * T + 2), ‖dp S a t‖ ^ (2 * k))
          + ∫ t in (T - 2)..(2 * T + 2), ‖dp S (bcoef a (Real.log y)) t‖ ^ (2 * k))) := by ring
    _ ≤ 17 * (Real.log T * M) := by linarith
    _ = 187 * T * Real.log T ^ 2 * (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k := by
        rw [hM]; ring

end MertensSound.LS

#print axioms MertensSound.LS.largeSieve
