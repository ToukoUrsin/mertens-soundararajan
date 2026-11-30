/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.Basic
import ZetaMoments.SP.Main
import ZetaMoments.MUb.Main
import MertensSound.Basic
import MertensSound.AT.Triv

/-!
# AT: Dpoly is its prime part up to (log y)/2 + O(1); prime part and square part of soundPoly
-/

namespace MertensSound.AT

open ZetaMoments

lemma mem_primesUpTo {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ primesUpTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  unfold primesUpTo
  simp only [Finset.mem_filter, Finset.mem_Icc]
  rw [Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1.one_lt.le, h2⟩, h1⟩

lemma prime_of_mem_primesUpTo {x : ℝ} {p : ℕ} (hp : p ∈ primesUpTo x) : p.Prime := by
  unfold primesUpTo at hp
  exact (Finset.mem_filter.mp hp).2

/-- Coefficient of the prime part of Dpoly. -/
noncomputable def dcoef (y : ℝ) (p : ℕ) : ℂ :=
  (Real.log p : ℂ) * (p : ℂ) ^ (-(1 / 2 : ℂ)) * ((1 - Real.log p / Real.log y : ℝ) : ℂ)

lemma dterm_prime (y c : ℝ) {p : ℕ} (hp : p.Prime) :
    dterm y c p = dcoef y p * (p : ℂ) ^ (-((c : ℂ) * Complex.I)) := by
  unfold dterm dcoef
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, neg_add, Complex.cpow_add _ _ hp0]
  ring

lemma sum_prime_dterm (y c : ℝ) :
    ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, dterm y c n
      = ∑ p ∈ primesUpTo y, dcoef y p * (p : ℂ) ^ (-((c : ℂ) * Complex.I)) := by
  unfold primesUpTo
  exact Finset.sum_congr rfl fun p hp => dterm_prime y c (Finset.mem_filter.mp hp).2

/-- The majorant Λ(n) n^(-1/2) of the summand of Dpoly. -/
noncomputable def fw (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 / 2) : ℝ)

lemma fw_nonneg (n : ℕ) : 0 ≤ fw n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

lemma fw_prime_sq {p : ℕ} (hp : p.Prime) : fw (p ^ 2) = Real.log p / p := by
  unfold fw
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  have h : (((p ^ 2 : ℕ) : ℝ)) ^ (-(1 / 2) : ℝ) = (p : ℝ)⁻¹ := by
    rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp0.le]
  rw [h, div_eq_mul_inv]

lemma sum_fw_sq_le {y : ℝ} (hy : 2 ≤ y) :
    ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter SP.IsPrimeSq, fw n ≤ Real.log y / 2 + Real.log 4 := by
  rw [SP.filter_isPrimeSq (by linarith),
    Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h)]
  have h1 : ∑ p ∈ primesUpTo (Real.sqrt y), fw (p ^ 2) = MUb.A ⌊Real.sqrt y⌋₊ := by
    rw [MUb.A_eq]
    unfold primesUpTo MUb.P
    exact Finset.sum_congr rfl fun p hp => fw_prime_sq (Finset.mem_filter.mp hp).2
  rw [h1]
  have hs1 : 1 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hN : 1 ≤ ⌊Real.sqrt y⌋₊ := Nat.floor_pos.mpr hs1
  have hA := MUb.A_le _ hN
  have hfl : ((⌊Real.sqrt y⌋₊ : ℕ) : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg _)
  have hlog : Real.log ((⌊Real.sqrt y⌋₊ : ℕ) : ℝ) ≤ Real.log y / 2 := by
    rw [← Real.log_sqrt (by linarith)]
    exact Real.log_le_log (by exact_mod_cast hN) hfl
  linarith

lemma sum_fw_rest_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ ¬ SP.IsPrimeSq n), fw n
      ≤ 12 * ∑' q, tailG q := by
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ ¬ SP.IsPrimeSq n), fw n
      = ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ ¬ SP.IsPrimeSq n)).filter IsPrimePow,
          fw n := by
        rw [Finset.sum_filter IsPrimePow]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with h
        · rfl
        · have h0 : ArithmeticFunction.vonMangoldt n = 0 :=
            ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h
          simp [fw, h0]
    _ ≤ ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ ¬ SP.IsPrimeSq n)).filter IsPrimePow,
          12 * (n : ℝ) ^ (-(5 / 12) : ℝ) :=
        Finset.sum_le_sum fun n hn => vonMangoldt_mul_le
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
    _ = 12 * ∑ n ∈ ((Finset.Icc 1 N).filter
          (fun n => ¬ n.Prime ∧ ¬ SP.IsPrimeSq n)).filter IsPrimePow,
          (n : ℝ) ^ (-(5 / 12) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 12 * ∑' q, tailG q := by
        refine mul_le_mul_of_nonneg_left (sum_tailG_le _ fun n hn => ?_) (by norm_num)
        obtain ⟨hn1, hpp⟩ := Finset.mem_filter.mp hn
        obtain ⟨-, hnp, hnsq⟩ := Finset.mem_filter.mp hn1
        exact SP.rest_form hpp hnp hnsq

lemma sum_fw_nonprime_le {y : ℝ} (hy : 2 ≤ y) :
    ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime), fw n
      ≤ Real.log y / 2 + Real.log 4 + 12 * ∑' q, tailG q := by
  have h0 := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime)) SP.IsPrimeSq fw
  have h1 : ∑ n ∈ ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime)).filter SP.IsPrimeSq, fw n
      ≤ ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter SP.IsPrimeSq, fw n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun n _ _ => fw_nonneg n)
  have h2 : ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime)).filter (fun n => ¬ SP.IsPrimeSq n)
      = (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime ∧ ¬ SP.IsPrimeSq n) := by
    ext n; simp only [Finset.mem_filter, and_assoc]
  rw [h2] at h0
  linarith [sum_fw_sq_le hy, sum_fw_rest_le ⌊y⌋₊]

/-- The constant in the splitting of Dpoly. -/
noncomputable def Cd : ℝ := Real.log 4 + 12 * ∑' q, tailG q

lemma Cd_nonneg : 0 ≤ Cd := by
  unfold Cd
  have h1 := tsum_tailG_nonneg
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  linarith

/-- Dpoly is its prime part up to (log y)/2 + Cd. -/
theorem dpoly_split {y : ℝ} (hy : 2 ≤ y) (c : ℝ) :
    ‖Dpoly y c‖ ≤ ‖∑ p ∈ primesUpTo y, dcoef y p * (p : ℂ) ^ (-((c : ℂ) * Complex.I))‖
      + Real.log y / 2 + Cd := by
  have hsplit : Dpoly y c = ∑ p ∈ primesUpTo y, dcoef y p * (p : ℂ) ^ (-((c : ℂ) * Complex.I))
      + ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime), dterm y c n := by
    rw [dpoly_eq, ← sum_prime_dterm, Finset.sum_filter_add_sum_filter_not]
  have h1 : ‖∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime), dterm y c n‖
      ≤ Real.log y / 2 + Cd := by
    calc ‖∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime), dterm y c n‖
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime), ‖dterm y c n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime), fw n :=
          Finset.sum_le_sum fun n hn => norm_dterm_le hy c (Finset.mem_filter.mp hn).1
      _ ≤ Real.log y / 2 + Cd := by
          have h := sum_fw_nonprime_le hy
          unfold Cd; linarith
  rw [hsplit]
  have h2 := norm_add_le (∑ p ∈ primesUpTo y, dcoef y p * (p : ℂ) ^ (-((c : ℂ) * Complex.I)))
    (∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime), dterm y c n)
  linarith

lemma norm_dcoef_sq_le {y : ℝ} (hy : 2 ≤ y) {p : ℕ} (hp : p ∈ primesUpTo y) :
    ‖dcoef y p‖ ^ 2 ≤ Real.log y * (Real.log p / p) := by
  unfold primesUpTo at hp
  obtain ⟨hmem, hpp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hw0, hw1⟩ := dweight_mem hy hmem
  have h1 : 1 ≤ p := hpp.one_lt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h1)
  have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hmem).2
  have hle : Real.log p ≤ Real.log y := Real.log_le_log hp0 hpy
  have hre : (-(1 / 2 : ℂ)).re = -(1 / 2) := by simp
  have hnorm : ‖dcoef y p‖
      = Real.log p * (p : ℝ) ^ (-(1 / 2) : ℝ) * (1 - Real.log p / Real.log y) := by
    unfold dcoef
    simp only [norm_mul, Complex.norm_real, Complex.norm_natCast_cpow_of_pos h1, hre,
      Real.norm_of_nonneg hlogp, Real.norm_of_nonneg hw0]
  have hr0 : 0 ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  have hb : ‖dcoef y p‖ ≤ Real.log p * (p : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [hnorm]
    calc Real.log p * (p : ℝ) ^ (-(1 / 2) : ℝ) * (1 - Real.log p / Real.log y)
        ≤ Real.log p * (p : ℝ) ^ (-(1 / 2) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hw1 (mul_nonneg hlogp hr0)
      _ = _ := mul_one _
  calc ‖dcoef y p‖ ^ 2 ≤ (Real.log p * (p : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = Real.log p * (Real.log p / p) := by rw [mul_pow, rpow_neg_half_sq hp0.le]; ring
    _ ≤ Real.log y * (Real.log p / p) :=
        mul_le_mul_of_nonneg_right hle (div_nonneg hlogp hp0.le)

lemma sum_norm_dcoef_le {y : ℝ} (hy : 2 ≤ y) :
    ∑ p ∈ primesUpTo y, ‖dcoef y p‖ ^ 2 ≤ Real.log y * (Real.log y + Real.log 4) := by
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hN : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hA := MUb.A_le _ hN
  have hfl : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hlog : Real.log ((⌊y⌋₊ : ℕ) : ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast hN) hfl
  calc ∑ p ∈ primesUpTo y, ‖dcoef y p‖ ^ 2
      ≤ ∑ p ∈ primesUpTo y, Real.log y * (Real.log p / p) :=
        Finset.sum_le_sum fun p hp => norm_dcoef_sq_le hy hp
    _ = Real.log y * MUb.A ⌊y⌋₊ := by rw [MUb.A_eq, Finset.mul_sum]; rfl
    _ ≤ Real.log y * (Real.log y + Real.log 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hlogy.le

end MertensSound.AT
