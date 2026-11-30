/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import ZetaMoments.DPb.Main

/-!
# Sharper form of Soundararajan's Lemma 3

Off-diagonal term `4 x^k (1 + log x^k) k!` instead of `2 x^(2k)`, using
`1/|log(m/n)| ≤ max(m,n)/|m-n|` and a harmonic sum.
-/

namespace ZetaMoments.DPb

open Complex MeasureTheory intervalIntegral Finset

/-- Expansion of the mean square into kernel integrals. -/
theorem integral_norm_sq_le_kernel {ι : Type*} (s : Finset ι) (A : ι → ℂ) (lam : ι → ℝ)
    (a b : ℝ) :
    ∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2
      ≤ ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ *
          ‖∫ t in a..b, Complex.exp (((lam i - lam j : ℝ) : ℂ) * t * I)‖ := by
  have hpt : ∀ t : ℝ, ((‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ s, ∑ j ∈ s, A i * (starRingEnd ℂ) (A j) *
          Complex.exp (((lam i - lam j : ℝ) : ℂ) * t * I) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    rw [show A i * Complex.exp ((lam i : ℂ) * t * I) *
        ((starRingEnd ℂ) (A j) * Complex.exp ((lam j : ℂ) * t * -I))
        = A i * (starRingEnd ℂ) (A j) *
          (Complex.exp ((lam i : ℂ) * t * I) * Complex.exp ((lam j : ℂ) * t * -I)) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have hint : ((∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ s, ∑ j ∈ s, A i * (starRingEnd ℂ) (A j) *
          ∫ t in a..b, Complex.exp (((lam i - lam j : ℝ) : ℂ) * t * I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro j _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro i _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  calc ∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2
      ≤ ‖((∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ *
          ‖∫ t in a..b, Complex.exp (((lam i - lam j : ℝ) : ℂ) * t * I)‖ := by
        rw [hint]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]

/-- Mean value bound with a general off-diagonal weight `K i j ≥ 2 / |λ_i - λ_j|`. -/
theorem meanValue_weighted {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → ℂ) (lam : ι → ℝ)
    (K : ι → ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hK : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → lam i - lam j ≠ 0 ∧ 2 / |lam i - lam j| ≤ K i j)
    (hK0 : ∀ i ∈ s, 0 ≤ K i i) :
    ∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2
      ≤ (b - a) * ∑ i ∈ s, ‖A i‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ * K i j := by
  have hJ : ∀ i ∈ s, ∀ j ∈ s,
      ‖∫ t in a..b, Complex.exp (((lam i - lam j : ℝ) : ℂ) * t * I)‖
        ≤ (if i = j then b - a else 0) + K i j := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      rw [sub_self, norm_integral_exp_zero a b hab]
      simp only [ite_true]
      linarith [hK0 i hi]
    · simp only [hij, ite_false, zero_add]
      obtain ⟨h0, hle⟩ := hK i hi j hj hij
      exact (norm_integral_exp_le _ a b h0).trans hle
  calc ∫ t in a..b, ‖∑ i ∈ s, A i * Complex.exp ((lam i : ℂ) * t * I)‖ ^ 2
      ≤ ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ *
          ‖∫ t in a..b, Complex.exp (((lam i - lam j : ℝ) : ℂ) * t * I)‖ :=
        integral_norm_sq_le_kernel s A lam a b
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ * ((if i = j then b - a else 0) + K i j) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_left (hJ i hi j hj) (by positivity)
    _ = (b - a) * ∑ i ∈ s, ‖A i‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ * K i j := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [hi, ite_true]; ring

/-- Schur-type bound for a symmetric nonnegative kernel with bounded row sums. -/
lemma sum_mul_kernel_le {ι : Type*} (s : Finset ι) (u : ι → ℝ) (K : ι → ι → ℝ)
    (hK : ∀ i j, K i j = K j i) (hK0 : ∀ i j, 0 ≤ K i j) (C : ℝ)
    (hC : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ C) :
    ∑ i ∈ s, ∑ j ∈ s, u i * u j * K i j ≤ C * ∑ i ∈ s, u i ^ 2 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, u i * u j * K i j
      ≤ ∑ i ∈ s, ∑ j ∈ s, (u i ^ 2 / 2 * K i j + u j ^ 2 / 2 * K i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (sq_nonneg (u i - u j)) (hK0 i j)]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, u j ^ 2 / 2 * K i j = ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 / 2 * K i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hK]
  have h3 : ∀ i ∈ s, ∑ j ∈ s, u i ^ 2 / 2 * K i j ≤ u i ^ 2 / 2 * C := by
    intro i hi
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hC i hi) (by positivity)
  have h4 : ∑ i ∈ s, ∑ j ∈ s, (u i ^ 2 / 2 * K i j + u j ^ 2 / 2 * K i j)
      = 2 * ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 / 2 * K i j := by
    simp_rw [Finset.sum_add_distrib]
    rw [h2]; ring
  have h5 : 2 * ∑ i ∈ s, u i ^ 2 / 2 * C = C * ∑ i ∈ s, u i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  calc ∑ i ∈ s, ∑ j ∈ s, u i * u j * K i j
      ≤ ∑ i ∈ s, ∑ j ∈ s, (u i ^ 2 / 2 * K i j + u j ^ 2 / 2 * K i j) := h1
    _ = 2 * ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 / 2 * K i j := h4
    _ ≤ 2 * ∑ i ∈ s, u i ^ 2 / 2 * C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) zero_le_two
    _ = C * ∑ i ∈ s, u i ^ 2 := h5

/-- Harmonic sum bound (the term `j = 0` is `0⁻¹ = 0`). -/
lemma harmonic_range_le (L : ℕ) : ∑ j ∈ Finset.range (L + 1), (j : ℝ)⁻¹ ≤ 1 + Real.log L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · subst h0; simp
    · have h := log_sep_aux (n := L + 1) hpos (Nat.lt_add_one L) ((L + 1 : ℕ) : ℝ) le_rfl
      have hL1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
      have h' : (((L + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((L + 1 : ℕ) : ℝ) - Real.log L := by
        have h6 := mul_le_mul_of_nonneg_left h (inv_pos.2 hL1).le
        rwa [mul_one, inv_mul_cancel_left₀ hL1.ne'] at h6
      linarith

/-- Row sums of the kernel `1/|m-n|` (the term `n = m` is `0⁻¹ = 0`). -/
lemma row_sum_le (L m : ℕ) (hm : m ≤ L) :
    ∑ n ∈ Finset.range (L + 1), |(m : ℝ) - n|⁻¹
      ≤ 2 * ∑ j ∈ Finset.range (L + 1), (j : ℝ)⁻¹ := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1))
    (fun n => n < m) (fun n : ℕ => |(m : ℝ) - n|⁻¹)
  have hinj1 : Set.InjOn (fun n : ℕ => m - n)
      ((Finset.range (L + 1)).filter (fun n => n < m) : Finset ℕ) := by
    intro n1 h1 n2 h2 h
    have h1' : n1 < m := (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2
    have h2' : n2 < m := (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2
    have h' : m - n1 = m - n2 := h
    omega
  have hinj2 : Set.InjOn (fun n : ℕ => n - m)
      ((Finset.range (L + 1)).filter (fun n => ¬ n < m) : Finset ℕ) := by
    intro n1 h1 n2 h2 h
    have h1' : ¬ n1 < m := (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2
    have h2' : ¬ n2 < m := (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2
    have h' : n1 - m = n2 - m := h
    omega
  have hp1 : ∑ n ∈ (Finset.range (L + 1)).filter (fun n => n < m), |(m : ℝ) - n|⁻¹
      ≤ ∑ j ∈ Finset.range (L + 1), (j : ℝ)⁻¹ := by
    calc ∑ n ∈ (Finset.range (L + 1)).filter (fun n => n < m), |(m : ℝ) - n|⁻¹
        = ∑ n ∈ (Finset.range (L + 1)).filter (fun n => n < m), (((m - n : ℕ) : ℝ))⁻¹ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hlt : n < m := (Finset.mem_filter.1 hn).2
          have hc : (n : ℝ) ≤ m := by exact_mod_cast hlt.le
          rw [Nat.cast_sub hlt.le, abs_of_nonneg (by linarith)]
      _ = ∑ j ∈ ((Finset.range (L + 1)).filter (fun n => n < m)).image (fun n : ℕ => m - n),
            (j : ℝ)⁻¹ := (Finset.sum_image (f := fun j : ℕ => (j : ℝ)⁻¹) hinj1).symm
      _ ≤ ∑ j ∈ Finset.range (L + 1), (j : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
          intro j hj
          obtain ⟨n, hn, hnj⟩ := Finset.mem_image.1 hj
          have hlt : n < m := (Finset.mem_filter.1 hn).2
          have hnj' : m - n = j := hnj
          rw [Finset.mem_range]; omega
  have hp2 : ∑ n ∈ (Finset.range (L + 1)).filter (fun n => ¬ n < m), |(m : ℝ) - n|⁻¹
      ≤ ∑ j ∈ Finset.range (L + 1), (j : ℝ)⁻¹ := by
    calc ∑ n ∈ (Finset.range (L + 1)).filter (fun n => ¬ n < m), |(m : ℝ) - n|⁻¹
        = ∑ n ∈ (Finset.range (L + 1)).filter (fun n => ¬ n < m), (((n - m : ℕ) : ℝ))⁻¹ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hge : m ≤ n := not_lt.1 (Finset.mem_filter.1 hn).2
          have hc : (m : ℝ) ≤ n := by exact_mod_cast hge
          rw [Nat.cast_sub hge, abs_sub_comm, abs_of_nonneg (by linarith)]
      _ = ∑ j ∈ ((Finset.range (L + 1)).filter (fun n => ¬ n < m)).image (fun n : ℕ => n - m),
            (j : ℝ)⁻¹ := (Finset.sum_image (f := fun j : ℕ => (j : ℝ)⁻¹) hinj2).symm
      _ ≤ ∑ j ∈ Finset.range (L + 1), (j : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
          intro j hj
          obtain ⟨n, hn, hnj⟩ := Finset.mem_image.1 hj
          have hnL : n < L + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
          have hnj' : n - m = j := hnj
          rw [Finset.mem_range]; omega
  calc ∑ n ∈ Finset.range (L + 1), |(m : ℝ) - n|⁻¹
      = ∑ n ∈ (Finset.range (L + 1)).filter (fun n => n < m), |(m : ℝ) - n|⁻¹
        + ∑ n ∈ (Finset.range (L + 1)).filter (fun n => ¬ n < m), |(m : ℝ) - n|⁻¹ := hsplit.symm
    _ ≤ ∑ j ∈ Finset.range (L + 1), (j : ℝ)⁻¹ + ∑ j ∈ Finset.range (L + 1), (j : ℝ)⁻¹ :=
        add_le_add hp1 hp2
    _ = 2 * ∑ j ∈ Finset.range (L + 1), (j : ℝ)⁻¹ := (two_mul _).symm

lemma kernel_aux {m n : ℕ} (hm : 0 < m) (hmn : m < n) (X : ℝ) (hn : (n : ℝ) ≤ X) :
    0 < Real.log n - Real.log m ∧
      2 / (Real.log n - Real.log m) ≤ 2 * X * ((n : ℝ) - m)⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hn' : (0 : ℝ) < n := hm'.trans hmn'
  have hd : (0 : ℝ) < (n : ℝ) - m := by linarith
  have h1 : Real.log ((m : ℝ) / n) ≤ (m : ℝ) / n - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm' hn')
  rw [Real.log_div hm'.ne' hn'.ne'] at h1
  have he : ((n : ℝ) - m) / n = 1 - m / n := by rw [sub_div, div_self hn'.ne']
  have hlog : ((n : ℝ) - m) / n ≤ Real.log n - Real.log m := by rw [he]; linarith
  have hq : 0 < ((n : ℝ) - m) / n := div_pos hd hn'
  refine ⟨hq.trans_le hlog, ?_⟩
  calc 2 / (Real.log n - Real.log m) ≤ 2 / (((n : ℝ) - m) / n) :=
        div_le_div_of_nonneg_left zero_le_two hq hlog
    _ = 2 * n * ((n : ℝ) - m)⁻¹ := by rw [div_div_eq_mul_div, div_eq_mul_inv]
    _ ≤ 2 * X * ((n : ℝ) - m)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn zero_le_two) (inv_pos.2 hd).le

/-- `2 / |log m - log n| ≤ 2 X / |m - n|` for distinct positive integers `m, n ≤ X`. -/
lemma kernel_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) (X : ℝ)
    (hmX : (m : ℝ) ≤ X) (hnX : (n : ℝ) ≤ X) :
    (-Real.log m) - (-Real.log n) ≠ 0 ∧
      2 / |(-Real.log m) - (-Real.log n)| ≤ 2 * X * |(m : ℝ) - n|⁻¹ := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨hpos, hle⟩ := kernel_aux hm h X hnX
    have e : (-Real.log m) - (-Real.log n) = Real.log n - Real.log m := by ring
    have hd : (0 : ℝ) < (n : ℝ) - m := by
      have : (m : ℝ) < n := by exact_mod_cast h
      linarith
    have e2 : |(m : ℝ) - n| = (n : ℝ) - m := by rw [abs_sub_comm, abs_of_pos hd]
    rw [e, abs_of_pos hpos, e2]
    exact ⟨hpos.ne', hle⟩
  · obtain ⟨hpos, hle⟩ := kernel_aux hn h X hmX
    have e : (-Real.log m) - (-Real.log n) = -(Real.log m - Real.log n) := by ring
    have hd : (0 : ℝ) < (m : ℝ) - n := by
      have : (n : ℝ) < m := by exact_mod_cast h
      linarith
    rw [e, abs_neg, abs_of_pos hpos, abs_of_pos hd]
    exact ⟨neg_ne_zero.2 hpos.ne', hle⟩

/-- Soundararajan's Lemma 3 with the sharper off-diagonal term `4 x^k (1 + log x^k) k!`
(extra; `Main.lean` has `dirichletPolyMoment`). -/
theorem dirichletPolyMoment_sharp (k : ℕ) (x a b : ℝ) (S : Finset ℕ) (c : ℕ → ℂ) (hab : a ≤ b)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ x) :
    ∫ t in a..b, ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * k)
      ≤ ((b - a) + 4 * x ^ k * (1 + Real.log (x ^ k))) * (k.factorial : ℝ)
          * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · subst hSe
    simp only [Finset.sum_empty, norm_zero]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [mul_zero, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        Nat.factorial_zero, Nat.cast_one, Real.log_one, add_zero]
      linarith
    · have h2k : 2 * k ≠ 0 := by omega
      have hk' : k ≠ 0 := by omega
      rw [zero_pow h2k, zero_pow hk']
      simp
  · obtain ⟨p₀, hp₀⟩ := hSne
    have hx2 : (2 : ℝ) ≤ x := by
      have h := hS p₀ hp₀
      exact (by exact_mod_cast h.1.two_le : (2 : ℝ) ≤ p₀).trans h.2
    have hx0 : 0 < x := by linarith
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
    set T := Fintype.piFinset fun _ : Fin k => S with hT
    set N := T.image (fun f => ∏ i, f i) with hN
    set A : ℕ → ℂ := fun n => ∑ f ∈ T.filter (fun f => ∏ i, f i = n), ∏ i, c (f i) with hA
    have hint : ∀ t : ℝ, ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * k)
        = ‖∑ n ∈ N, A n * Complex.exp (((-Real.log ((n : ℕ) : ℝ) : ℝ) : ℂ) * t * I)‖ ^ 2 := by
      intro t
      have e : ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * k)
          = ‖(∑ p ∈ S, c p * (p : ℂ) ^ (-(t * I))) ^ k‖ ^ 2 := by
        rw [norm_pow, ← pow_mul, mul_comm k 2]
      rw [e]
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (pow_eq_dirichlet k S hSp c t)
    simp_rw [hint]
    have hNpos : ∀ n ∈ N, 0 < n ∧ (n : ℝ) ≤ x ^ k := by
      intro n hn
      obtain ⟨f, hf, hfn⟩ := Finset.mem_image.1 hn
      have hfS := Fintype.mem_piFinset.1 hf
      have hfn' : ∏ i, f i = n := hfn
      subst hfn'
      refine ⟨Finset.prod_pos fun i _ => (hSp _ (hfS i)).pos, ?_⟩
      rw [Nat.cast_prod]
      calc ∏ i : Fin k, ((f i : ℕ) : ℝ) ≤ ∏ _i : Fin k, x :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hS _ (hfS i)).2)
        _ = x ^ k := by simp
    have hX1 : 1 ≤ x ^ k := one_le_pow₀ (by linarith)
    have hX0 : 0 ≤ x ^ k := by linarith
    have hLpos : 0 < ⌊x ^ k⌋₊ := Nat.floor_pos.2 hX1
    have hNL : N ⊆ Finset.range (⌊x ^ k⌋₊ + 1) := fun n hn =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hNpos n hn).2))
    have hK0 : ∀ m n : ℕ, 0 ≤ 2 * x ^ k * |(m : ℝ) - n|⁻¹ := fun m n =>
      mul_nonneg (mul_nonneg zero_le_two hX0) (inv_nonneg.2 (abs_nonneg _))
    have hker : ∀ m ∈ N, ∀ n ∈ N, m ≠ n →
        (-Real.log (m : ℝ)) - (-Real.log (n : ℝ)) ≠ 0 ∧
          2 / |(-Real.log (m : ℝ)) - (-Real.log (n : ℝ))| ≤ 2 * x ^ k * |(m : ℝ) - n|⁻¹ :=
      fun m hm n hn hmn =>
        kernel_le (hNpos m hm).1 (hNpos n hn).1 hmn (x ^ k) (hNpos m hm).2 (hNpos n hn).2
    have hmv := meanValue_weighted N A (fun n : ℕ => -Real.log (n : ℝ))
      (fun m n : ℕ => 2 * x ^ k * |(m : ℝ) - n|⁻¹) a b hab hker (fun m _ => hK0 m m)
    have hrow : ∀ m ∈ N, ∑ n ∈ N, 2 * x ^ k * |(m : ℝ) - n|⁻¹
        ≤ 2 * x ^ k * (2 * (1 + Real.log (x ^ k))) := by
      intro m hm
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hX0)
      have hmL : m ≤ ⌊x ^ k⌋₊ := Nat.le_floor (hNpos m hm).2
      calc ∑ n ∈ N, |(m : ℝ) - n|⁻¹ ≤ ∑ n ∈ Finset.range (⌊x ^ k⌋₊ + 1), |(m : ℝ) - n|⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hNL
              (fun n _ _ => inv_nonneg.2 (abs_nonneg _))
        _ ≤ 2 * ∑ j ∈ Finset.range (⌊x ^ k⌋₊ + 1), (j : ℝ)⁻¹ := row_sum_le _ m hmL
        _ ≤ 2 * (1 + Real.log (⌊x ^ k⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_range_le _) zero_le_two
        _ ≤ 2 * (1 + Real.log (x ^ k)) := by
            have hl : Real.log (⌊x ^ k⌋₊ : ℝ) ≤ Real.log (x ^ k) :=
              Real.log_le_log (by exact_mod_cast hLpos) (Nat.floor_le hX0)
            linarith
    have hoff : ∑ m ∈ N, ∑ n ∈ N, ‖A m‖ * ‖A n‖ * (2 * x ^ k * |(m : ℝ) - n|⁻¹)
        ≤ 2 * x ^ k * (2 * (1 + Real.log (x ^ k))) * ∑ n ∈ N, ‖A n‖ ^ 2 :=
      sum_mul_kernel_le N (fun n => ‖A n‖) (fun m n : ℕ => 2 * x ^ k * |(m : ℝ) - n|⁻¹)
        (fun m n => by
          show 2 * x ^ k * |(m : ℝ) - n|⁻¹ = 2 * x ^ k * |(n : ℝ) - m|⁻¹
          rw [abs_sub_comm])
        hK0 _ hrow
    have h2 : ∑ n ∈ N, ‖A n‖ ^ 2 ≤ (k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k :=
      sum_norm_sq_coeff_le k S hSp c
    have hlog : 0 ≤ Real.log (x ^ k) := Real.log_nonneg hX1
    have hcoef : 0 ≤ (b - a) + 4 * x ^ k * (1 + Real.log (x ^ k)) := by
      have h4 : 0 ≤ 4 * x ^ k * (1 + Real.log (x ^ k)) :=
        mul_nonneg (mul_nonneg (by norm_num) hX0) (by linarith)
      linarith
    calc ∫ t in a..b,
          ‖∑ n ∈ N, A n * Complex.exp (((-Real.log ((n : ℕ) : ℝ) : ℝ) : ℂ) * t * I)‖ ^ 2
        ≤ (b - a) * ∑ n ∈ N, ‖A n‖ ^ 2
          + ∑ m ∈ N, ∑ n ∈ N, ‖A m‖ * ‖A n‖ * (2 * x ^ k * |(m : ℝ) - n|⁻¹) := hmv
      _ ≤ (b - a) * ∑ n ∈ N, ‖A n‖ ^ 2
          + 2 * x ^ k * (2 * (1 + Real.log (x ^ k))) * ∑ n ∈ N, ‖A n‖ ^ 2 :=
          add_le_add le_rfl hoff
      _ = ((b - a) + 4 * x ^ k * (1 + Real.log (x ^ k))) * ∑ n ∈ N, ‖A n‖ ^ 2 := by ring
      _ ≤ ((b - a) + 4 * x ^ k * (1 + Real.log (x ^ k)))
            * ((k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k) :=
          mul_le_mul_of_nonneg_left h2 hcoef
      _ = ((b - a) + 4 * x ^ k * (1 + Real.log (x ^ k))) * (k.factorial : ℝ)
            * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by ring

end ZetaMoments.DPb

#print axioms ZetaMoments.DPb.dirichletPolyMoment_sharp
