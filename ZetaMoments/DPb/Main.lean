/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import ZetaMoments.Basic
import ZetaMoments.DPb.MeanValue
import ZetaMoments.DPb.Tuples

/-!
# Soundararajan's Lemma 3: moments of Dirichlet polynomials over primes
-/

namespace ZetaMoments.DPb

open Complex Finset

/-- `n^{-it} = exp(-i t log n)` -/
lemma natCast_cpow_neg_mul_I (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    (n : ℂ) ^ (-(t * I)) = Complex.exp (((-Real.log n : ℝ) : ℂ) * t * I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.natCast_log]
  congr 1
  rw [Complex.ofReal_neg]
  ring

/-- The `k`-th power of a Dirichlet polynomial over primes, as a Dirichlet polynomial. -/
lemma pow_eq_dirichlet (k : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ) (t : ℝ) :
    (∑ p ∈ S, c p * (p : ℂ) ^ (-(t * I))) ^ k
      = ∑ n ∈ ((Fintype.piFinset fun _ : Fin k => S).image
            (fun f : Fin k → ℕ => ∏ i, f i) : Finset ℕ),
          (∑ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter
              (fun f : Fin k → ℕ => ∏ i, f i = n), ∏ i, c (f i))
            * Complex.exp (((-Real.log ((n : ℕ) : ℝ) : ℝ) : ℂ) * t * I) := by
  rw [Finset.sum_pow']
  refine (Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k → ℕ => ∏ i, f i)
    (t := (Fintype.piFinset fun _ : Fin k => S).image (fun f => ∏ i, f i))
    (fun f hf => Finset.mem_image_of_mem _ hf) _).symm.trans ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf' := Finset.mem_filter.1 hf
  have hfS := Fintype.mem_piFinset.1 hf'.1
  have hfn : ∏ i, f i = n := hf'.2
  subst hfn
  rw [Finset.prod_mul_distrib]
  congr 1
  have hpos : ∀ i, f i ≠ 0 := fun i => (hS _ (hfS i)).ne_zero
  rw [Finset.prod_congr rfl (fun i _ => natCast_cpow_neg_mul_I (f i) (hpos i) t),
    ← Complex.exp_sum]
  congr 1
  rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast hpos i)]
  simp only [Complex.ofReal_neg, Complex.ofReal_sum, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul]

lemma log_sep_aux {m n : ℕ} (hm : 0 < m) (hmn : m < n) (X : ℝ) (hn : (n : ℝ) ≤ X) :
    1 ≤ X * (Real.log n - Real.log m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := hm'.trans (by exact_mod_cast hmn)
  have h1 : Real.log ((m : ℝ) / n) ≤ (m : ℝ) / n - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm' hn')
  rw [Real.log_div hm'.ne' hn'.ne'] at h1
  have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have h4 : (m : ℝ) / n + 1 / n ≤ 1 := by
    rw [← add_div, div_le_one hn']; exact h2
  have h3 : (1 : ℝ) / n ≤ Real.log n - Real.log m := by linarith
  have h5 : (0 : ℝ) ≤ 1 / n := by positivity
  calc (1 : ℝ) = n * (1 / n) := by field_simp
    _ ≤ X * (Real.log n - Real.log m) := mul_le_mul hn h3 h5 (hn'.le.trans hn)

/-- Logarithms of distinct positive integers `≤ X` are `1/X`-separated. -/
lemma log_sep {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) (X : ℝ)
    (hmX : (m : ℝ) ≤ X) (hnX : (n : ℝ) ≤ X) :
    1 ≤ X * |(-Real.log m) - (-Real.log n)| := by
  have hX : 0 ≤ X := le_trans (Nat.cast_nonneg m) hmX
  rcases lt_or_gt_of_ne hne with h | h
  · refine (log_sep_aux hm h X hnX).trans (mul_le_mul_of_nonneg_left ?_ hX)
    rw [show Real.log n - Real.log m = (-Real.log m) - (-Real.log n) by ring]
    exact le_abs_self _
  · refine (log_sep_aux hn h X hmX).trans (mul_le_mul_of_nonneg_left ?_ hX)
    rw [show Real.log m - Real.log n = -((-Real.log m) - (-Real.log n)) by ring]
    exact neg_le_abs _

/-- Soundararajan's Lemma 3 (crude off-diagonal form). -/
theorem dirichletPolyMoment : ZetaMoments.DirichletPolyMoment := by
  intro k x a b S c hab hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · subst hSe
    simp only [Finset.sum_empty, norm_zero]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [mul_zero, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        Nat.factorial_zero, Nat.cast_one]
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
    have hsep : ∀ m ∈ N, ∀ n ∈ N, m ≠ n →
        1 ≤ x ^ k * |(-Real.log m) - (-Real.log n)| := by
      intro m hm n hn hmn
      exact log_sep (hNpos m hm).1 (hNpos n hn).1 hmn (x ^ k) (hNpos m hm).2 (hNpos n hn).2
    have hmv := meanValue N A (fun n : ℕ => -Real.log (n : ℝ)) (x ^ k) a b hab
      (pow_pos hx0 k).le hsep
    refine hmv.trans ?_
    have h2 : ∑ n ∈ N, ‖A n‖ ^ 2 ≤ (k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k :=
      sum_norm_sq_coeff_le k S hSp c
    have h1 : ∑ n ∈ N, ‖A n‖ ≤ (∑ p ∈ S, ‖c p‖) ^ k := sum_norm_coeff_le k S c
    have hcard : (#S : ℝ) ≤ x := by
      have hsub : S ⊆ Finset.Ioc 0 ⌊x⌋₊ := fun p hp =>
        Finset.mem_Ioc.2 ⟨(hSp p hp).pos, Nat.le_floor (hS p hp).2⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Ioc, Nat.sub_zero] at h
      exact (by exact_mod_cast h : (#S : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0.le)
    have h3 : (∑ p ∈ S, ‖c p‖) ^ 2 ≤ x * ∑ p ∈ S, ‖c p‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq.trans
        (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun p _ => by positivity))
    have h4 : (∑ n ∈ N, ‖A n‖) ^ 2 ≤ x ^ k * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by
      calc (∑ n ∈ N, ‖A n‖) ^ 2 ≤ ((∑ p ∈ S, ‖c p‖) ^ k) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => norm_nonneg _) h1 2
        _ = ((∑ p ∈ S, ‖c p‖) ^ 2) ^ k := by ring
        _ ≤ (x * ∑ p ∈ S, ‖c p‖ ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h3 k
        _ = x ^ k * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by rw [mul_pow]
    have hba : 0 ≤ b - a := by linarith
    calc (b - a) * ∑ n ∈ N, ‖A n‖ ^ 2 + 2 * x ^ k * (∑ n ∈ N, ‖A n‖) ^ 2
        ≤ (b - a) * ((k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k)
          + 2 * x ^ k * (x ^ k * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hba)
            (mul_le_mul_of_nonneg_left h4 (mul_nonneg zero_le_two (pow_pos hx0 k).le))
      _ = ((b - a) * (k.factorial : ℝ) + 2 * x ^ (2 * k)) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by ring

end ZetaMoments.DPb

#print axioms ZetaMoments.DPb.dirichletPolyMoment
