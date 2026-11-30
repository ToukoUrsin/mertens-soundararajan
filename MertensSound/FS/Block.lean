/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.FS.Defs

/-!
# FS: the sum over one dyadic block, and over all blocks
-/

namespace MertensSound.FS

open Real

theorem block_aux {c l a e X T : ℝ} (h1 : c ≤ T * l * a) (h2 : l * a * e ≤ X) (he : 0 ≤ e)
    (hT : 0 ≤ T) : c * e ≤ T * X :=
  calc c * e ≤ (T * l * a) * e := mul_le_mul_of_nonneg_right h1 he
    _ = T * (l * a * e) := by ring
    _ ≤ T * X := mul_le_mul_of_nonneg_left h2 hT

/-- One block: group the intervals by level; the bottom level is bounded trivially, the higher
ones by AtypicalCount at the previous level and BlockOpt. -/
theorem block_sum {Ca B T0a C₂ x X T : ℝ}
    (hAT : ∀ T V : ℝ, T0a ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 →
      ∀ S : Finset ℕ,
        (∀ n ∈ S, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧
          ∃ t : ℝ, (n : ℝ) ≤ t ∧ t ≤ n + 1 ∧ ¬ Typical T V t) →
        (S.card : ℝ) ≤ T * Real.log T ^ B *
          Real.exp (-(V * Real.log (V / Real.log (Real.log T)))
            + 2 * V * Real.log (Real.log V) + Ca * V))
    (hBO : ∀ V : ℝ, Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 →
      Real.log T ^ B *
        Real.exp (-(V * Real.log (V / Real.log (Real.log T)))
          + 2 * V * Real.log (Real.log V) + Ca * V) *
        Real.exp ((V + 1) * max 0 (Real.log (Real.log x / Real.log T))
          + 3 * (V + 1) * Real.log (Real.log (V + 1)) + C₂ * (V + 1)) ≤ X)
    (hlo : Efun C₂ x T (Vlo T) ≤ X)
    (hT0 : T0a ≤ T) (hTpos : 0 < T) (hmu : 0 ≤ Real.log T / Real.log (Real.log T))
    (hlohi : Vlo T ≤ Vhi T)
    (S : Finset ℕ) (hS : ∀ m ∈ S, T ≤ (m : ℝ) ∧ (m : ℝ) + 1 ≤ 2 * T ∧ AllTyp T (Vhi T) m)
    (hcard : (S.card : ℝ) ≤ T) :
    ∑ m ∈ S, Efun C₂ x T (level T m) ≤ ((Vhi T : ℝ) + 1) * (T * X) := by
  classical
  have hX0 : 0 ≤ X := le_trans (Efun_pos _ _ _ _).le hlo
  have hmaps : ∀ m ∈ S, level T m ∈ Finset.range (Vhi T + 1) := fun m hm =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (level_le hlohi (hS m hm).2.2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have key : ∀ V ∈ Finset.range (Vhi T + 1),
      ∑ m ∈ S with level T m = V, Efun C₂ x T (level T m) ≤ T * X := by
    intro V _
    have hin : ∑ m ∈ S with level T m = V, Efun C₂ x T (level T m)
        = ((S.filter (fun m => level T m = V)).card : ℝ) * Efun C₂ x T V := by
      rw [Finset.sum_congr rfl (fun m hm => by rw [(Finset.mem_filter.mp hm).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hin]
    rcases (S.filter (fun m => level T m = V)).eq_empty_or_nonempty with he | ⟨m0, hm0⟩
    · rw [he]
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg hTpos.le hX0
    have hm0' := Finset.mem_filter.mp hm0
    have hall0 := (hS m0 hm0'.1).2.2
    have hVlo : Vlo T ≤ V := by
      rw [← hm0'.2]; exact (level_spec ⟨Vhi T, hlohi, hall0⟩).1
    have hVhi : V ≤ Vhi T := by
      rw [← hm0'.2]; exact level_le hlohi hall0
    have hcardV : ((S.filter (fun m => level T m = V)).card : ℝ) ≤ T :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hcard
    rcases Nat.eq_or_lt_of_le hVlo with heq | hlt
    · subst heq
      exact mul_le_mul hcardV hlo (Efun_pos _ _ _ _).le hTpos.le
    · obtain ⟨V₀, rfl⟩ : ∃ V₀, V = V₀ + 1 := ⟨V - 1, by omega⟩
      have hV₀ : Vlo T ≤ V₀ := by omega
      have h1 : Real.log (Real.log T) ^ 2 ≤ (V₀ : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hV₀)
      have h2 : (V₀ : ℝ) ≤ Real.log T / Real.log (Real.log T) + 1 := by
        have h3 := Nat.ceil_lt_add_one hmu
        have h4 : ((V₀ + 1 : ℕ) : ℝ) ≤ (Vhi T : ℝ) := by exact_mod_cast hVhi
        push_cast at h4
        unfold Vhi at h4
        linarith
      have hc := hAT T V₀ hT0 h1 h2 (S.filter (fun m => level T m = V₀ + 1)) (fun m hm => by
        have hm' := Finset.mem_filter.mp hm
        obtain ⟨a, b, c⟩ := hS m hm'.1
        exact ⟨a, by linarith, level_pred hm'.2 hV₀⟩)
      have hb := hBO V₀ h1 h2
      have hE : Efun C₂ x T ((V₀ + 1 : ℕ) : ℝ)
          = Real.exp (((V₀ : ℝ) + 1) * max 0 (Real.log (Real.log x / Real.log T))
            + 3 * ((V₀ : ℝ) + 1) * Real.log (Real.log ((V₀ : ℝ) + 1)) + C₂ * ((V₀ : ℝ) + 1)) := by
        rw [Nat.cast_add, Nat.cast_one]; rfl
      rw [hE]
      exact block_aux hc hb (Real.exp_pos _).le hTpos.le
  calc ∑ V ∈ Finset.range (Vhi T + 1), ∑ m ∈ S with level T m = V, Efun C₂ x T (level T m)
      ≤ ∑ _V ∈ Finset.range (Vhi T + 1), T * X := Finset.sum_le_sum key
    _ = ((Vhi T : ℝ) + 1) * (T * X) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- All blocks: the sum over n ∈ [2^j0, 2^J) splits according to the dyadic scale. -/
theorem blocks_sum {C₂ x Y : ℝ} {j0 J : ℕ} (hY : 0 ≤ Y)
    (hB : ∀ j : ℕ, j0 ≤ j → j < J → ∀ S : Finset ℕ,
      (∀ m ∈ S, (2 : ℝ) ^ j ≤ (m : ℝ) ∧ (m : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ j) →
      (S.card : ℝ) ≤ (2 : ℝ) ^ j →
      ∑ m ∈ S, Efun C₂ x ((2 : ℝ) ^ j) (level ((2 : ℝ) ^ j) m) ≤ Y * (2 : ℝ) ^ j) :
    ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Efun C₂ x (Tn m) (level (Tn m) m) / Tn m
      ≤ (J : ℝ) * Y := by
  classical
  have hmaps : ∀ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Nat.log 2 m ∈ Finset.Ico j0 J := by
    intro m hm
    rw [Finset.mem_Ico] at hm ⊢
    have hm0 : m ≠ 0 := by have := Nat.one_le_two_pow (n := j0); omega
    exact ⟨(Nat.le_log_iff_pow_le (by norm_num) hm0).mpr hm.1,
      (Nat.log_lt_iff_lt_pow (by norm_num) hm0).mpr hm.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have key : ∀ j ∈ Finset.Ico j0 J,
      ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J) with Nat.log 2 m = j,
        Efun C₂ x (Tn m) (level (Tn m) m) / Tn m ≤ Y := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hT : (0 : ℝ) < 2 ^ j := by positivity
    have hTn : ∀ m ∈ (Finset.Ico (2 ^ j0) (2 ^ J)).filter (fun m => Nat.log 2 m = j),
        Tn m = (2 : ℝ) ^ j := by
      intro m hm
      unfold Tn; rw [(Finset.mem_filter.mp hm).2]
    have hcongr : ∀ m ∈ (Finset.Ico (2 ^ j0) (2 ^ J)).filter (fun m => Nat.log 2 m = j),
        Efun C₂ x (Tn m) (level (Tn m) m) / Tn m
          = Efun C₂ x ((2 : ℝ) ^ j) (level ((2 : ℝ) ^ j) m) / (2 : ℝ) ^ j := by
      intro m hm
      rw [hTn m hm]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, div_le_iff₀ hT]
    apply hB j hj.1 hj.2
    · intro m hm
      have hm1 := (Finset.mem_filter.mp hm).1
      rw [Finset.mem_Ico] at hm1
      have hm0 : 1 ≤ m := le_trans Nat.one_le_two_pow hm1.1
      have h1 := Tn_le hm0
      have h2 := succ_le_two_Tn m
      rw [hTn m hm] at h1 h2
      exact ⟨h1, h2⟩
    · have hsub : (Finset.Ico (2 ^ j0) (2 ^ J)).filter (fun m => Nat.log 2 m = j)
          ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
        rw [Finset.mem_Ico] at hm1 ⊢
        have hm0 : m ≠ 0 := by have := Nat.one_le_two_pow (n := j0); omega
        rw [← hm2]
        exact ⟨Nat.pow_log_le_self 2 hm0, Nat.lt_pow_succ_log_self (by norm_num) m⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc
      have h2 : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
      rw [h2] at hc
      exact_mod_cast hc
  calc ∑ j ∈ Finset.Ico j0 J, ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J) with Nat.log 2 m = j,
        Efun C₂ x (Tn m) (level (Tn m) m) / Tn m
      ≤ ∑ _j ∈ Finset.Ico j0 J, Y := Finset.sum_le_sum key
    _ = ((J - j0 : ℕ) : ℝ) * Y := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (J : ℝ) * Y := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le J j0) hY

/-- Shifted sums are dominated. -/
theorem sum_pred_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (a b : ℕ) :
    ∑ n ∈ Finset.Ico (a + 1) b, f (n - 1) ≤ ∑ m ∈ Finset.Ico a b, f m := by
  rcases b with _ | b
  · simp
  · have h := Finset.sum_Ico_add' (fun n => f (n - 1)) a b 1
    simp only [Nat.add_sub_cancel] at h
    rw [← h]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico le_rfl (Nat.le_succ b)) (fun n _ _ => hf n)

theorem sum_succ_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (a b : ℕ) :
    ∑ n ∈ Finset.Ico (a + 1) b, f n ≤ ∑ m ∈ Finset.Ico a b, f m :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico (Nat.le_succ a) le_rfl) (fun n _ _ => hf n)

end MertensSound.FS
