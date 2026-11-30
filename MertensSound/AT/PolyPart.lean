/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.Basic
import ZetaMoments.SP.Main
import ZetaMoments.MUb.Main
import MertensSound.Basic
import MertensSound.AT.DSplit

/-!
# AT: soundPoly is its prime part up to (1/2) log log x + O(1)
-/

namespace MertensSound.AT

open ZetaMoments

/-- Coefficient of the prime part of soundPoly at real part σ. -/
noncomputable def acoef (x σ : ℝ) (p : ℕ) : ℂ :=
  (p : ℂ) ^ (-(σ : ℂ)) * ((Real.log (x / p) / Real.log x : ℝ) : ℂ)

lemma primePart_eq (x σ t : ℝ) :
    primePart x ((σ : ℂ) + (t : ℂ) * Complex.I)
      = ∑ p ∈ primesUpTo x, acoef x σ p * (p : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
  unfold primePart
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (prime_of_mem_primesUpTo hp).ne_zero
  unfold acoef
  rw [neg_add, Complex.cpow_add _ _ hp0]
  ring

lemma norm_acoef_sq_le {x σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ) {p : ℕ}
    (hp : p ∈ primesUpTo x) : ‖acoef x σ p‖ ^ 2 ≤ 1 / (p : ℝ) := by
  obtain ⟨hpp, hpx⟩ := (mem_primesUpTo (by linarith)).mp hp
  have h1 : 1 ≤ p := hpp.one_lt.le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hw0 : 0 ≤ Real.log (x / p) / Real.log x :=
    div_nonneg (Real.log_nonneg ((one_le_div hp0).mpr hpx)) hlogx.le
  have hw1 : Real.log (x / p) / Real.log x ≤ 1 := by
    rw [div_le_one hlogx]
    exact Real.log_le_log (by positivity) (div_le_self (by linarith) hp1)
  have hre : (-(σ : ℂ)).re = -σ := by simp
  have hnorm : ‖acoef x σ p‖ = (p : ℝ) ^ (-σ) * (Real.log (x / p) / Real.log x) := by
    unfold acoef
    simp only [norm_mul, Complex.norm_real, Complex.norm_natCast_cpow_of_pos h1, hre,
      Real.norm_of_nonneg hw0]
  have hr : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hr0 : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
  have hb : ‖acoef x σ p‖ ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [hnorm]
    calc (p : ℝ) ^ (-σ) * (Real.log (x / p) / Real.log x)
        ≤ (p : ℝ) ^ (-σ) * 1 := mul_le_mul_of_nonneg_left hw1 hr0
      _ = (p : ℝ) ^ (-σ) := mul_one _
      _ ≤ _ := hr
  calc ‖acoef x σ p‖ ^ 2 ≤ ((p : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = 1 / (p : ℝ) := by rw [rpow_neg_half_sq hp0.le, one_div]

lemma norm_squarePart_le {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖squarePart x s‖ ≤ 1 / 2 * ∑ p ∈ primesUpTo (Real.sqrt x), (1 : ℝ) / p := by
  unfold squarePart
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨hpp, hpx⟩ := (mem_primesUpTo (Real.sqrt_nonneg x)).mp hp
  have h1 : 1 ≤ p := hpp.one_lt.le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hp2 : (p : ℝ) ^ 2 ≤ x := (Real.le_sqrt hp0.le (by linarith)).mp hpx
  have hp21 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1
  have hp20 : (0 : ℝ) < (p : ℝ) ^ 2 := by linarith
  have hw0 : 0 ≤ Real.log (x / (p : ℝ) ^ 2) / Real.log x :=
    div_nonneg (Real.log_nonneg ((one_le_div hp20).mpr hp2)) hlogx.le
  have hw1 : Real.log (x / (p : ℝ) ^ 2) / Real.log x ≤ 1 := by
    rw [div_le_one hlogx]
    exact Real.log_le_log (by positivity) (div_le_self (by linarith) hp21)
  have hre : (-(2 * s)).re = -(2 * s.re) := by simp
  have hr : (p : ℝ) ^ (-(2 * s.re)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hr0 : 0 ≤ (p : ℝ) ^ (-(2 * s.re)) := by positivity
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real]; norm_num
  have hnorm : ‖(1 / 2 : ℂ) * (p : ℂ) ^ (-(2 * s))
        * ((Real.log (x / (p : ℝ) ^ 2) / Real.log x : ℝ) : ℂ)‖
      = 1 / 2 * (p : ℝ) ^ (-(2 * s.re)) * (Real.log (x / (p : ℝ) ^ 2) / Real.log x) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast_cpow_of_pos h1, hre,
      Real.norm_of_nonneg hw0, h12]
  rw [hnorm]
  calc 1 / 2 * (p : ℝ) ^ (-(2 * s.re)) * (Real.log (x / (p : ℝ) ^ 2) / Real.log x)
      ≤ 1 / 2 * (p : ℝ) ^ (-1 : ℝ) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hw1 hw0 (by positivity)
    _ = 1 / 2 * (1 / (p : ℝ)) := by rw [Real.rpow_neg_one]; ring

/-- soundPoly is bounded by its prime part plus Csp + (1/2)(log log x + Cm). -/
lemma soundPoly_le {Csp Cm : ℝ}
    (hsp : ∀ (x : ℝ) (s : ℂ), 2 ≤ x → 1 / 2 ≤ s.re →
      ‖soundPoly x s - primePart x s - squarePart x s‖ ≤ Csp)
    (hm : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + Cm)
    {x σ : ℝ} (hx : 4 ≤ x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖soundPoly x ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ‖∑ p ∈ primesUpTo x, acoef x σ p * (p : ℂ) ^ (-((t : ℂ) * Complex.I))‖
        + Csp + 1 / 2 * (Real.log (Real.log x) + Cm) := by
  have hs : 1 / 2 ≤ ((σ : ℂ) + (t : ℂ) * Complex.I).re := by rw [re_add_mul_I]; exact hσ
  have h1 := hsp x _ (by linarith) hs
  have h2 := norm_squarePart_le (by linarith : (2 : ℝ) ≤ x) hs
  have hsq2 : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h3 := hm (Real.sqrt x) hsq2
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hls : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
  have h4 : Real.log (Real.log (Real.sqrt x)) ≤ Real.log (Real.log x) := by
    rw [hls]; exact Real.log_le_log (by linarith) (by linarith)
  have hn : ‖soundPoly x ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ‖soundPoly x ((σ : ℂ) + (t : ℂ) * Complex.I)
            - primePart x ((σ : ℂ) + (t : ℂ) * Complex.I)
            - squarePart x ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        + ‖primePart x ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        + ‖squarePart x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    calc ‖soundPoly x ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        = ‖(soundPoly x ((σ : ℂ) + (t : ℂ) * Complex.I)
            - primePart x ((σ : ℂ) + (t : ℂ) * Complex.I)
            - squarePart x ((σ : ℂ) + (t : ℂ) * Complex.I))
          + primePart x ((σ : ℂ) + (t : ℂ) * Complex.I)
          + squarePart x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by congr 1; ring
      _ ≤ _ := norm_add₃_le
  rw [primePart_eq] at hn h1
  linarith

lemma sum_norm_acoef_le {Cm : ℝ}
    (hm : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + Cm)
    {x σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ) :
    ∑ p ∈ primesUpTo x, ‖acoef x σ p‖ ^ 2 ≤ Real.log (Real.log x) + Cm :=
  (Finset.sum_le_sum fun p hp => norm_acoef_sq_le hx hσ hp).trans (hm x hx)

end MertensSound.AT
