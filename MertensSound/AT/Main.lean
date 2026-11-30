/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.Basic
import ZetaMoments.SP.Main
import ZetaMoments.MUb.Main
import ZetaMoments.PI.Main
import MertensSound.Basic
import MertensSound.AT.AllTyp
import MertensSound.AT.Count

/-!
# AT: AtypicalCount (from the large sieve) and AllTypical
-/

namespace MertensSound.AT

open ZetaMoments

/-- (AT) Few unit intervals [n, n+1], n in [T, 2T], contain a point that is not V-typical. -/
theorem atypicalCount (hLS : MertensSound.LargeSieve) : MertensSound.AtypicalCount := by
  obtain ⟨C, hC1, hC⟩ := ls_pos hLS
  obtain ⟨Csp, hsp⟩ := ZetaMoments.SP.soundPolySplit
  obtain ⟨Cm, hm⟩ := ZetaMoments.MUb.mertensUpper
  have hCd := Cd_nonneg
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + |Cm| + 2 * |Csp| + (10 + 20 * Cd) + 800 + 16 * (1 + Cd) :=
    ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; linarith [abs_nonneg Cm, abs_nonneg Csp]
  have hKm : Cm ≤ K := by rw [hK]; linarith [le_abs_self Cm, abs_nonneg Csp]
  have hKsp : 2 * Csp ≤ K := by rw [hK]; linarith [le_abs_self Csp, abs_nonneg Cm]
  have hKd : 10 + 20 * Cd ≤ K := by rw [hK]; linarith [abs_nonneg Cm, abs_nonneg Csp]
  have hK800 : 800 ≤ K := by rw [hK]; linarith [abs_nonneg Cm, abs_nonneg Csp]
  have hKd' : 16 * (1 + Cd) ≤ K := by rw [hK]; linarith [abs_nonneg Cm, abs_nonneg Csp]
  obtain ⟨T₀, hreg⟩ := regime K hK1
  refine ⟨2049 + 3 * C, 3, T₀, fun T V hT hV1 hV2 S hS => ?_⟩
  have R := hreg T V hT hV1 hV2
  classical
  have hV1' : 1 ≤ V := R.hu1.trans R.hVu
  have hV0 : 0 < V := by linarith
  have hT0 : 0 < T := by linarith [R.hT3]
  have hlv1 : 1 ≤ Real.log V := hK1.trans R.hK
  have hllv : 0 ≤ Real.log (Real.log V) := Real.log_nonneg hlv1
  have hsub : S ⊆ S.filter (BadPoly T V) ∪ (S.filter (BadShell T V) ∪ S.filter (BadCore T V)) := by
    intro n hn
    obtain ⟨-, -, t, ht1, ht2, hbad⟩ := hS n hn
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases ha : ‖soundPoly (xlen T V)
        (((1 / 2 + V / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 * V
    · by_cases hb : ∀ c : ℝ, |c - t| ≤ 1 → ‖Dpoly (xlen T V) c‖ ≤ Real.log T / 10
      · right; right
        exact ⟨hn, t, ht1, ht2, fun hc => hbad ⟨ha, hb, hc⟩⟩
      · right; left
        exact ⟨hn, t, ht1, ht2, hb⟩
    · left
      exact ⟨hn, t, ht1, ht2, ha⟩
  have hcard : (S.card : ℝ) ≤ ((S.filter (BadPoly T V)).card : ℝ)
      + (((S.filter (BadShell T V)).card : ℝ) + ((S.filter (BadCore T V)).card : ℝ)) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S.filter (BadPoly T V))
      (S.filter (BadShell T V) ∪ S.filter (BadCore T V))
    have h3 := Finset.card_union_le (S.filter (BadShell T V)) (S.filter (BadCore T V))
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_left h3 _))
  have ha := count_poly hC1 hC hsp hm hK1 hKm hKsp R (S.filter (BadPoly T V)) (fun n hn =>
    ⟨(hS n (Finset.mem_filter.mp hn).1).1, (hS n (Finset.mem_filter.mp hn).1).2.1,
      (Finset.mem_filter.mp hn).2⟩)
  have hb := count_shell hC1 hC hK1 hKd hK800 R (S.filter (BadShell T V)) (fun n hn =>
    ⟨(hS n (Finset.mem_filter.mp hn).1).1, (hS n (Finset.mem_filter.mp hn).1).2.1,
      (Finset.mem_filter.mp hn).2⟩)
  have hc := count_core hC1 hC hK1 hKd' R (S.filter (BadCore T V)) (fun n hn =>
    ⟨(hS n (Finset.mem_filter.mp hn).1).1, (hS n (Finset.mem_filter.mp hn).1).2.1,
      (Finset.mem_filter.mp hn).2⟩)
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = -(V * Real.log (V / Real.log (Real.log T)))
      + 2 * V * Real.log (Real.log V) + 2049 * V := ⟨_, rfl⟩
  have hCT : 0 ≤ C * T * Real.log T ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hT0.le) (sq_nonneg _)
  have hVllv : 0 ≤ V * Real.log (Real.log V) := mul_nonneg hV0.le hllv
  have ha' : ((S.filter (BadPoly T V)).card : ℝ)
      ≤ C * T * Real.log T ^ 2 * Real.exp (E0 + Real.log V) :=
    ha.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [hE0]; linarith)) hCT)
  have hb' : ((S.filter (BadShell T V)).card : ℝ)
      ≤ C * T * Real.log T ^ 2 * Real.exp (E0 + Real.log V) :=
    hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [hE0]; linarith)) hCT)
  have hc' : ((S.filter (BadCore T V)).card : ℝ)
      ≤ C * T * Real.log T ^ 2 * Real.exp (E0 + Real.log V) :=
    hc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [hE0])) hCT)
  have hexpV : Real.exp (E0 + Real.log V) = Real.exp E0 * V := by
    rw [Real.exp_add, Real.exp_log hV0]
  rw [hexpV] at ha' hb' hc'
  have h3C : 3 * C * V ≤ Real.exp (3 * C * V) * Real.log T := by
    have h1 : 3 * C ≤ Real.exp (3 * C * V) := by
      have h := Real.add_one_le_exp (3 * C * V)
      have h' : 3 * C * 1 ≤ 3 * C * V := mul_le_mul_of_nonneg_left hV1' (by linarith)
      linarith
    exact mul_le_mul h1 R.hVl hV0.le (Real.exp_pos _).le
  have hrpow : Real.log T ^ (3 : ℝ) = Real.log T ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have hexp : -(V * Real.log (V / Real.log (Real.log T))) + 2 * V * Real.log (Real.log V)
      + (2049 + 3 * C) * V = E0 + 3 * C * V := by rw [hE0]; ring
  rw [hrpow, hexp, Real.exp_add]
  have hpos : 0 ≤ T * Real.log T ^ 2 * Real.exp E0 :=
    mul_nonneg (mul_nonneg hT0.le (sq_nonneg _)) (Real.exp_pos _).le
  calc (S.card : ℝ) ≤ 3 * (C * T * Real.log T ^ 2 * (Real.exp E0 * V)) := by linarith
    _ = (T * Real.log T ^ 2 * Real.exp E0) * (3 * C * V) := by ring
    _ ≤ (T * Real.log T ^ 2 * Real.exp E0) * (Real.exp (3 * C * V) * Real.log T) :=
        mul_le_mul_of_nonneg_left h3C hpos
    _ = T * Real.log T ^ (3 : ℕ) * (Real.exp E0 * Real.exp (3 * C * V)) := by ring

end MertensSound.AT

#print axioms MertensSound.AT.atypicalCount
#print axioms MertensSound.AT.allTypical
