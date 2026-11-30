/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# AT: elementary sums and a convergent majorant for prime powers `p^k`, `k ≥ 3`
-/

namespace MertensSound.AT

/-- `∑_{n ≤ N} n^{-1/2} ≤ 2 √N`. -/
lemma sum_rpow_neg_half_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hb : (0 : ℝ) < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have ha : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have hb2 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have ha2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    have h1 : ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      exact (one_div _).symm
    rw [h1]
    have h2 : 1 / Real.sqrt ((N + 1 : ℕ) : ℝ)
        ≤ 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt N := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt N)]
    linarith

/-- For `0 < q ≤ 1` and `k ≥ r - 1`: `q^k ≤ exp ((r - 1) log q)`. -/
lemma pow_le_exp_of_le_one {q r : ℝ} {k : ℕ} (hq : 0 < q) (hq1 : q ≤ 1) (hk : r - 1 ≤ k) :
    q ^ k ≤ Real.exp ((r - 1) * Real.log q) := by
  have hl : Real.log q ≤ 0 := Real.log_nonpos hq.le hq1
  calc q ^ k = Real.exp (k * Real.log q) := by rw [Real.exp_nat_mul, Real.exp_log hq]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hk hl)

/-- `Λ(n) n^{-1/2} ≤ 12 n^{-5/12}`. -/
lemma vonMangoldt_mul_le {n : ℕ} (hn : 1 ≤ n) :
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 / 2) : ℝ)
      ≤ 12 * (n : ℝ) ^ (-(5 / 12) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ArithmeticFunction.vonMangoldt n ≤ 12 * (n : ℝ) ^ ((1 / 12 : ℝ)) := by
    have h := Real.log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1 / 12)
    have h2 := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have e : (n : ℝ) ^ ((1 / 12 : ℝ)) / (1 / 12) = 12 * (n : ℝ) ^ ((1 / 12 : ℝ)) := by ring
    linarith
  have h3 : (n : ℝ) ^ (-(5 / 12) : ℝ) = (n : ℝ) ^ ((1 / 12 : ℝ)) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  rw [h3, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The majorant `((m+2)^(j+3))^(-5/12)`. -/
noncomputable def tailG (q : ℕ × ℕ) : ℝ := (((q.1 + 2) ^ (q.2 + 3) : ℕ) : ℝ) ^ (-(5 / 12) : ℝ)

lemma tailG_nonneg (q : ℕ × ℕ) : 0 ≤ tailG q := by unfold tailG; positivity

lemma tailG_le (q : ℕ × ℕ) :
    tailG q ≤ ((q.1 + 2 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ) * ((2 : ℝ) ^ (-(5 / 12) : ℝ)) ^ q.2 := by
  obtain ⟨m, j⟩ := q
  simp only [tailG]
  have hm : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [Nat.cast_pow, ← Real.rpow_pow_comm hm, pow_add, mul_comm]
  have h3 : (((m + 2 : ℕ) : ℝ) ^ (-(5 / 12) : ℝ)) ^ 3 = ((m + 2 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ) := by
    rw [← Real.rpow_mul_natCast hm]; norm_num
  rw [h3]
  have ha : ((m + 2 : ℕ) : ℝ) ^ (-(5 / 12) : ℝ) ≤ (2 : ℝ) ^ (-(5 / 12) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hm2 (by norm_num)
  have ha0 : 0 ≤ ((m + 2 : ℕ) : ℝ) ^ (-(5 / 12) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha j) (by positivity)

lemma summable_tailG : Summable tailG := by
  have h1 : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(5 / 4) : ℝ)) 2).mpr
      (Real.summable_nat_rpow.mpr (by norm_num))
  have hr : (2 : ℝ) ^ (-(5 / 12) : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 : Summable (fun j : ℕ => ((2 : ℝ) ^ (-(5 / 12) : ℝ)) ^ j) :=
    summable_geometric_of_lt_one (by positivity) hr
  have h := h1.mul_of_nonneg h2 (fun m => by show (0 : ℝ) ≤ _; positivity)
    (fun j => by show (0 : ℝ) ≤ _; positivity)
  exact Summable.of_nonneg_of_le tailG_nonneg tailG_le h

lemma tsum_tailG_nonneg : 0 ≤ ∑' q, tailG q := tsum_nonneg tailG_nonneg

/-- The sum of `n^(-5/12)` over any finite set of prime powers with exponent `≥ 3` is bounded
by an absolute constant. -/
lemma sum_tailG_le (R : Finset ℕ) (hR : ∀ n ∈ R, ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ n = p ^ k) :
    ∑ n ∈ R, (n : ℝ) ^ (-(5 / 12) : ℝ) ≤ ∑' q, tailG q := by
  classical
  choose! p k hp hk hn using hR
  have hinj : Set.InjOn (fun n => (p n - 2, k n - 3)) (R : Set ℕ) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    have hpa := (hp a ha).two_le
    have hpb := (hp b hb).two_le
    have hka := hk a ha
    have hkb := hk b hb
    have e1 : p a = p b := by omega
    have e2 : k a = k b := by omega
    calc a = p a ^ k a := hn a ha
      _ = p b ^ k b := by rw [e1, e2]
      _ = b := (hn b hb).symm
  calc ∑ n ∈ R, (n : ℝ) ^ (-(5 / 12) : ℝ) = ∑ n ∈ R, tailG (p n - 2, k n - 3) := by
        refine Finset.sum_congr rfl fun n hn' => ?_
        have hpa := (hp n hn').two_le
        have hka := hk n hn'
        simp only [tailG]
        rw [Nat.sub_add_cancel hpa, Nat.sub_add_cancel hka, ← hn n hn']
    _ = ∑ q ∈ R.image (fun n => (p n - 2, k n - 3)), tailG q := (Finset.sum_image hinj).symm
    _ ≤ ∑' q, tailG q := summable_tailG.sum_le_tsum _ (fun q _ => tailG_nonneg q)

/-- The square of x^(-1/2) is 1/x. -/
lemma rpow_neg_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (-(1 / 2) : ℝ)) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have h : (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
  rw [h, Real.rpow_neg_one]

lemma re_add_mul_I (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp

end MertensSound.AT
