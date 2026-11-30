/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# LS: real-analysis lemmas for the discrete large sieve

* sobolev_point: f u ≤ (1/4) ∫_c^{c+4} f + ∫_c^{c+4} G when |f'| ≤ G.
* sum_window_le: ∑_{n ∈ N} ∫_{n-2}^{n+2} h ≤ 4 ∫_{T-2}^{2T+2} h for h ≥ 0, N ⊆ [T, 2T].
-/

namespace MertensSound.LS

open MeasureTheory intervalIntegral

/-- |∫_a^b f'| ≤ ∫_c^d G for [a,b] ⊆ [c,d] and |f'| ≤ G. -/
lemma abs_integral_le_of_sub (f' G : ℝ → ℝ) (hf' : Continuous f') (hG : Continuous G)
    (hfG : ∀ t, |f' t| ≤ G t) (a b c d : ℝ) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    |∫ x in a..b, f' x| ≤ ∫ x in c..d, G x := by
  have hG0 : ∀ t, 0 ≤ G t := fun t => (abs_nonneg _).trans (hfG t)
  calc |∫ x in a..b, f' x| ≤ ∫ x in a..b, |f' x| := abs_integral_le_integral_abs hab
    _ ≤ ∫ x in a..b, G x :=
        integral_mono_on hab (hf'.abs.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
          (fun x _ => hfG x)
    _ ≤ ∫ x in c..d, G x :=
        integral_mono_interval hca hab hbd (Filter.Eventually.of_forall hG0)
          (hG.intervalIntegrable _ _)

/-- Sobolev-type bound on an interval of length 4. -/
lemma sobolev_point (f f' G : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hG : Continuous G) (hfG : ∀ t, |f' t| ≤ G t) (c d u : ℝ) (hd : d = c + 4)
    (hu1 : c ≤ u) (hu2 : u ≤ d) :
    f u ≤ (1 / 4) * (∫ s in c..d, f s) + ∫ s in c..d, G s := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hpt : ∀ s ∈ Set.Icc c d, f u - (∫ s in c..d, G s) ≤ f s := by
    intro s hs
    have h1 : ∫ x in s..u, f' x = f u - f s :=
      integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hf'.intervalIntegrable _ _)
    have h2 : |∫ x in s..u, f' x| ≤ ∫ s in c..d, G s := by
      rcases le_total s u with hsu | hus
      · exact abs_integral_le_of_sub f' G hf' hG hfG s u c d hs.1 hsu hu2
      · rw [integral_symm, abs_neg]
        exact abs_integral_le_of_sub f' G hf' hG hfG u s c d hu1 hus hs.2
    have h3 := (abs_le.1 h2).2
    linarith
  have hcd : c ≤ d := by linarith
  have hint : ∫ _s in c..d, (f u - (∫ s in c..d, G s)) ≤ ∫ s in c..d, f s :=
    integral_mono_on hcd (continuous_const.intervalIntegrable _ _) (hfc.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have e : d - c = 4 := by linarith
  rw [e] at hint
  linarith

/-- Unit windows [n+c, n+d], d = c+1, n ∈ N ⊆ [T,2T], are disjoint and lie in [T-2, 2T+2]. -/
lemma sum_unit_le (h : ℝ → ℝ) (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t) (T : ℝ) (hT : 0 ≤ T)
    (N : Finset ℕ) (hN : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) (c d : ℝ) (hd : d = c + 1)
    (hc1 : -2 ≤ c) (hc2 : c ≤ 1) :
    ∑ n ∈ N, ∫ t in ((n : ℝ) + c)..((n : ℝ) + d), h t ≤ ∫ t in (T - 2)..(2 * T + 2), h t := by
  subst hd
  have hsub : N ⊆ Finset.Ico ⌈T⌉₊ (⌊2 * T⌋₊ + 1) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hN n hn
    rw [Finset.mem_Ico]
    exact ⟨Nat.ceil_le.2 h1, Nat.lt_succ_of_le (Nat.le_floor h2)⟩
  have hmM : ⌈T⌉₊ ≤ ⌊2 * T⌋₊ + 1 :=
    (Nat.ceil_le_floor_add_one T).trans (Nat.succ_le_succ (Nat.floor_le_floor (by linarith)))
  have hadj := sum_integral_adjacent_intervals_Ico (a := fun n : ℕ => (n : ℝ) + c) (f := h)
    (μ := volume) hmM (fun k _ => hc.intervalIntegrable _ _)
  have e : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ)) + c = (n : ℝ) + (c + 1) := by
    intro n; push_cast; ring
  simp only [e] at hadj
  have hlo : T - 2 ≤ (⌈T⌉₊ : ℝ) + c := by
    have := Nat.le_ceil T
    linarith
  have hhi : (⌊2 * T⌋₊ : ℝ) + (c + 1) ≤ 2 * T + 2 := by
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 * T by linarith)
    linarith
  have hmid : (⌈T⌉₊ : ℝ) + c ≤ (⌊2 * T⌋₊ : ℝ) + (c + 1) := by
    have : (⌈T⌉₊ : ℝ) ≤ ((⌊2 * T⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hmM
    push_cast at this
    linarith
  calc ∑ n ∈ N, ∫ t in ((n : ℝ) + c)..((n : ℝ) + (c + 1)), h t
      ≤ ∑ n ∈ Finset.Ico ⌈T⌉₊ (⌊2 * T⌋₊ + 1), ∫ t in ((n : ℝ) + c)..((n : ℝ) + (c + 1)), h t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => integral_nonneg (by linarith) (fun t _ => h0 t))
    _ = ∫ t in ((⌈T⌉₊ : ℝ) + c)..((⌊2 * T⌋₊ : ℝ) + (c + 1)), h t := hadj
    _ ≤ ∫ t in (T - 2)..(2 * T + 2), h t :=
        integral_mono_interval hlo hmid hhi (Filter.Eventually.of_forall h0)
          (hc.intervalIntegrable _ _)

/-- Each real point lies in at most four of the unit pieces of the windows [n-2, n+2]. -/
lemma sum_window_le (h : ℝ → ℝ) (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t) (T : ℝ) (hT : 0 ≤ T)
    (N : Finset ℕ) (hN : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) :
    ∑ n ∈ N, ∫ t in ((n : ℝ) - 2)..((n : ℝ) + 2), h t
      ≤ 4 * ∫ t in (T - 2)..(2 * T + 2), h t := by
  have i : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b => hc.intervalIntegrable a b
  have split : ∀ x : ℝ, ∫ t in (x - 2)..(x + 2), h t
      = (∫ t in (x + (-2))..(x + (-1)), h t) + (∫ t in (x + (-1))..(x + 0), h t)
        + (∫ t in (x + 0)..(x + 1), h t) + (∫ t in (x + 1)..(x + 2), h t) := by
    intro x
    rw [integral_add_adjacent_intervals (i _ _) (i _ _),
      integral_add_adjacent_intervals (i _ _) (i _ _),
      integral_add_adjacent_intervals (i _ _) (i _ _), sub_eq_add_neg]
  have h1 := sum_unit_le h hc h0 T hT N hN (-2) (-1) (by norm_num) (by norm_num) (by norm_num)
  have h2 := sum_unit_le h hc h0 T hT N hN (-1) 0 (by norm_num) (by norm_num) (by norm_num)
  have h3 := sum_unit_le h hc h0 T hT N hN 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h4 := sum_unit_le h hc h0 T hT N hN 1 2 (by norm_num) (by norm_num) (by norm_num)
  simp only [split, Finset.sum_add_distrib]
  linarith

/-- Discrete-to-continuous step: points τ n within distance 2 of the integers n ∈ N ⊆ [T, 2T]. -/
lemma sum_points_le (f f' G : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hG : Continuous G) (hfG : ∀ t, |f' t| ≤ G t) (hf0 : ∀ t, 0 ≤ f t) (T : ℝ) (hT : 0 ≤ T)
    (N : Finset ℕ) (τ : ℕ → ℝ)
    (hN : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ |τ n - n| ≤ 2) :
    ∑ n ∈ N, f (τ n)
      ≤ (∫ t in (T - 2)..(2 * T + 2), f t) + 4 * ∫ t in (T - 2)..(2 * T + 2), G t := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hG0 : ∀ t, 0 ≤ G t := fun t => (abs_nonneg _).trans (hfG t)
  have hN' : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T := fun n hn => ⟨(hN n hn).1, (hN n hn).2.1⟩
  have h1 : ∀ n ∈ N, f (τ n) ≤ (1 / 4) * (∫ s in ((n : ℝ) - 2)..((n : ℝ) + 2), f s)
      + ∫ s in ((n : ℝ) - 2)..((n : ℝ) + 2), G s := by
    intro n hn
    have h := abs_le.1 (hN n hn).2.2
    exact sobolev_point f f' G hf hf' hG hfG ((n : ℝ) - 2) ((n : ℝ) + 2) (τ n) (by ring)
      (by linarith [h.1]) (by linarith [h.2])
  have h2 := sum_window_le f hfc hf0 T hT N hN'
  have h3 := sum_window_le G hG hG0 T hT N hN'
  calc ∑ n ∈ N, f (τ n)
      ≤ ∑ n ∈ N, ((1 / 4) * (∫ s in ((n : ℝ) - 2)..((n : ℝ) + 2), f s)
          + ∫ s in ((n : ℝ) - 2)..((n : ℝ) + 2), G s) := Finset.sum_le_sum h1
    _ = (1 / 4) * (∑ n ∈ N, ∫ s in ((n : ℝ) - 2)..((n : ℝ) + 2), f s)
          + ∑ n ∈ N, ∫ s in ((n : ℝ) - 2)..((n : ℝ) + 2), G s := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∫ t in (T - 2)..(2 * T + 2), f t) + 4 * ∫ t in (T - 2)..(2 * T + 2), G t := by
        linarith

end MertensSound.LS
