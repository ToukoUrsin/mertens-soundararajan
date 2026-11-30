/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# Tuples of primes with a given product

Coefficients of the `k`-th power of a Dirichlet polynomial over primes.
-/

namespace ZetaMoments.DPb

open Finset

/-- At most `k!` tuples of primes of length `k` have a given product (unique factorization). -/
lemma card_fiber_le (k : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    #((Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n)) ≤ k.factorial := by
  classical
  have key : ∀ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n),
      List.ofFn f ∈ (Nat.primeFactorsList n).permutations.toFinset := by
    intro f hf
    rw [mem_filter, Fintype.mem_piFinset] at hf
    rw [List.mem_toFinset, List.mem_permutations]
    refine Nat.primeFactorsList_unique (by rw [List.prod_ofFn]; exact hf.2) ?_
    intro p hp
    rw [List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact hS _ (hf.1 i)
  rcases ((Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n)).eq_empty_or_nonempty
    with hne | ⟨g, hg⟩
  · rw [hne]; simp
  · have hlen : (Nat.primeFactorsList n).length = k := by
      have := (List.mem_permutations.1 (List.mem_toFinset.1 (key g hg))).length_eq
      simpa using this.symm
    calc #((Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n))
        ≤ #((Nat.primeFactorsList n).permutations.toFinset) :=
          Finset.card_le_card_of_injOn (fun f => List.ofFn f) key
            (fun f _ g _ h => List.ofFn_injective h)
      _ ≤ (Nat.primeFactorsList n).permutations.length := List.toFinset_card_le _
      _ = k.factorial := by rw [List.length_permutations, hlen]

/-- `ℓ²` bound for the coefficients of the `k`-th power. -/
lemma sum_norm_sq_coeff_le (k : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ) :
    ∑ n ∈ (Fintype.piFinset fun _ : Fin k => S).image (fun f => ∏ i, f i),
        ‖∑ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n),
          ∏ i, c (f i)‖ ^ 2
      ≤ (k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by
  classical
  set T := Fintype.piFinset fun _ : Fin k => S with hT
  have h1 : ∀ n ∈ T.image (fun f => ∏ i, f i),
      ‖∑ f ∈ T.filter (fun f => ∏ i, f i = n), ∏ i, c (f i)‖ ^ 2
        ≤ (k.factorial : ℝ) * ∑ f ∈ T.filter (fun f => ∏ i, f i = n), ∏ i, ‖c (f i)‖ ^ 2 := by
    intro n _
    calc ‖∑ f ∈ T.filter (fun f => ∏ i, f i = n), ∏ i, c (f i)‖ ^ 2
        ≤ (∑ f ∈ T.filter (fun f => ∏ i, f i = n), ∏ i, ‖c (f i)‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [norm_prod]
      _ ≤ (#(T.filter (fun f => ∏ i, f i = n)) : ℝ) *
            ∑ f ∈ T.filter (fun f => ∏ i, f i = n), (∏ i, ‖c (f i)‖) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (k.factorial : ℝ) * ∑ f ∈ T.filter (fun f => ∏ i, f i = n), ∏ i, ‖c (f i)‖ ^ 2 := by
          have hc : (#(T.filter (fun f => ∏ i, f i = n)) : ℝ) ≤ (k.factorial : ℝ) := by
            exact_mod_cast card_fiber_le k S hS n
          have he : ∑ f ∈ T.filter (fun f => ∏ i, f i = n), (∏ i, ‖c (f i)‖) ^ 2
              = ∑ f ∈ T.filter (fun f => ∏ i, f i = n), ∏ i, ‖c (f i)‖ ^ 2 :=
            Finset.sum_congr rfl fun f _ => (Finset.prod_pow _ _ _).symm
          rw [he]
          exact mul_le_mul_of_nonneg_right hc
            (Finset.sum_nonneg fun f _ => Finset.prod_nonneg fun i _ => by positivity)
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [← Finset.mul_sum,
    Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image_of_mem _ hf), Finset.sum_pow']

/-- `ℓ¹` bound for the coefficients of the `k`-th power. -/
lemma sum_norm_coeff_le (k : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) :
    ∑ n ∈ (Fintype.piFinset fun _ : Fin k => S).image (fun f => ∏ i, f i),
        ‖∑ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n),
          ∏ i, c (f i)‖
      ≤ (∑ p ∈ S, ‖c p‖) ^ k := by
  classical
  set T := Fintype.piFinset fun _ : Fin k => S with hT
  have h1 : ∀ n ∈ T.image (fun f => ∏ i, f i),
      ‖∑ f ∈ T.filter (fun f => ∏ i, f i = n), ∏ i, c (f i)‖
        ≤ ∑ f ∈ T.filter (fun f => ∏ i, f i = n), ∏ i, ‖c (f i)‖ := by
    intro n _
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [norm_prod]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image_of_mem _ hf), Finset.sum_pow']

end ZetaMoments.DPb
