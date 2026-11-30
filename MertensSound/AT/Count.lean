/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import ZetaMoments.Basic
import MertensSound.Basic
import MertensSound.AT.PolyPart
import MertensSound.AT.Markov
import MertensSound.AT.Arith

/-!
# AT: the three counts (soundPoly, shell, core)
-/

namespace MertensSound.AT

open ZetaMoments

/-- Some point of [n, n+1] violates the soundPoly condition. -/
def BadPoly (T V : ℝ) (n : ℕ) : Prop :=
  ∃ t : ℝ, (n : ℝ) ≤ t ∧ t ≤ n + 1 ∧
    ¬ ‖soundPoly (xlen T V) (((1 / 2 + V / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 * V

/-- Some point of [n, n+1] violates the shell condition. -/
def BadShell (T V : ℝ) (n : ℕ) : Prop :=
  ∃ t : ℝ, (n : ℝ) ≤ t ∧ t ≤ n + 1 ∧
    ¬ ∀ c : ℝ, |c - t| ≤ 1 → ‖Dpoly (xlen T V) c‖ ≤ Real.log T / 10

/-- Some point of [n, n+1] violates the core condition. -/
def BadCore (T V : ℝ) (n : ℕ) : Prop :=
  ∃ t : ℝ, (n : ℝ) ≤ t ∧ t ≤ n + 1 ∧
    ¬ ‖Dpoly (ylen T V) t‖ ≤ Real.log T / (8 * Real.log V)

lemma xlen_facts {K T V : ℝ} (hK1 : 1 ≤ K) (R : Regime K T V) :
    0 < V ∧ Real.log (xlen T V) = Real.log T / V ∧ 4 ≤ Real.log T / V ∧ 5 ≤ xlen T V ∧
      xlen T V ^ ⌊V⌋₊ ≤ T ∧ 1 ≤ ⌊V⌋₊ ∧ K ≤ V := by
  have hV1 : 1 ≤ V := R.hu1.trans R.hVu
  have hV0 : 0 < V := by linarith
  have hT0 : 0 < T := by linarith [R.hT3]
  have hL4 : 4 ≤ Real.log T / V := by rw [le_div_iff₀ hV0]; exact R.hL
  have hlogx : Real.log (xlen T V) = Real.log T / V := by unfold xlen; rw [Real.log_exp]
  have hx5 : 5 ≤ xlen T V := by
    have h := Real.add_one_le_exp (Real.log T / V)
    have e : xlen T V = Real.exp (Real.log T / V) := rfl
    rw [e]; linarith
  have hk : ((⌊V⌋₊ : ℕ) : ℝ) ≤ V := Nat.floor_le hV0.le
  have hxk : xlen T V ^ ⌊V⌋₊ ≤ T := by
    have e : xlen T V = Real.exp (Real.log T / V) := rfl
    rw [e, ← Real.exp_nat_mul]
    calc Real.exp (((⌊V⌋₊ : ℕ) : ℝ) * (Real.log T / V))
        ≤ Real.exp (V * (Real.log T / V)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (by linarith))
      _ = T := by rw [mul_div_cancel₀ _ hV0.ne', Real.exp_log hT0]
  have hKV : K ≤ V := by
    have h1 : K * 1 ≤ K * Real.log V :=
      mul_le_mul_of_nonneg_left (by linarith [R.hK]) (by linarith)
    linarith [R.hKV]
  exact ⟨hV0, hlogx, hL4, hx5, hxk, Nat.floor_pos.mpr hV1, hKV⟩

lemma count_poly {C Csp Cm K T V : ℝ} (hC : 1 ≤ C) (hLS : LSProp C)
    (hsp : ∀ (x : ℝ) (s : ℂ), 2 ≤ x → 1 / 2 ≤ s.re →
      ‖soundPoly x s - primePart x s - squarePart x s‖ ≤ Csp)
    (hm : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + Cm)
    (hK1 : 1 ≤ K) (hKm : Cm ≤ K) (hKsp : 2 * Csp ≤ K) (R : Regime K T V) (N : Finset ℕ)
    (hN : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ BadPoly T V n) :
    (N.card : ℝ) ≤ C * T * Real.log T ^ 2 *
      Real.exp (-(V * Real.log (V / Real.log (Real.log T))) + Real.log V) := by
  obtain ⟨hV0, hlogx, hL4, hx5, hxk, hk1, hKV⟩ := xlen_facts hK1 R
  have hu1 := R.hu1
  have hu0 : 0 < Real.log (Real.log T) := by linarith
  have hσ : 1 / 2 ≤ 1 / 2 + V / Real.log T := by
    have := div_pos hV0 R.hl0; linarith
  have hloglogx : Real.log (Real.log (xlen T V)) = Real.log (Real.log T) - Real.log V := by
    rw [hlogx, Real.log_div R.hl0.ne' hV0.ne']
  have hlvK := R.hK
  have hA : ∑ p ∈ primesUpTo (xlen T V), ‖acoef (xlen T V) (1 / 2 + V / Real.log T) p‖ ^ 2
      ≤ Real.log (Real.log T) := by
    have h := sum_norm_acoef_le hm (by linarith : (2 : ℝ) ≤ xlen T V) hσ
    rw [hloglogx] at h; linarith
  have hN' : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ ∃ τ : ℝ, |τ - n| ≤ 2 ∧
      V ≤ ‖∑ p ∈ primesUpTo (xlen T V), acoef (xlen T V) (1 / 2 + V / Real.log T) p
            * (p : ℂ) ^ (-((τ : ℂ) * Complex.I))‖ := by
    intro n hn
    obtain ⟨h1, h2, t, ht1, ht2, hbad⟩ := hN n hn
    refine ⟨h1, h2, t, by rw [abs_le]; constructor <;> linarith, ?_⟩
    have hsl := soundPoly_le hsp hm (by linarith : (4 : ℝ) ≤ xlen T V) hσ t
    rw [hloglogx] at hsl
    rw [not_le] at hbad
    have hVu := R.hVu
    linarith
  have key := count_le hC hLS R.hT3 (by linarith : (2 : ℝ) ≤ xlen T V) hk1 hxk
    (acoef (xlen T V) (1 / 2 + V / Real.log T)) hA hV0 N hN'
  have hk_le : ((⌊V⌋₊ : ℕ) : ℝ) ≤ V := Nat.floor_le hV0.le
  have hk_ge : V - 1 ≤ ((⌊V⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one V; linarith
  have hq0 : 0 ≤ ((⌊V⌋₊ : ℕ) : ℝ) * Real.log (Real.log T) / V ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hu0.le) (sq_nonneg _)
  have hq1 : ((⌊V⌋₊ : ℕ) : ℝ) * Real.log (Real.log T) / V ^ 2 ≤ Real.log (Real.log T) / V := by
    rw [div_le_div_iff₀ (pow_pos hV0 2) hV0]
    have h := mul_le_mul_of_nonneg_right hk_le (mul_nonneg hu0.le hV0.le)
    nlinarith
  have hCT : 0 ≤ C * T * Real.log T ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith [R.hT3])) (sq_nonneg _)
  have hpow : (((⌊V⌋₊ : ℕ) : ℝ) * Real.log (Real.log T) / V ^ 2) ^ ⌊V⌋₊
      ≤ Real.exp (-(V * Real.log (V / Real.log (Real.log T))) + Real.log V) := by
    calc (((⌊V⌋₊ : ℕ) : ℝ) * Real.log (Real.log T) / V ^ 2) ^ ⌊V⌋₊
        ≤ (Real.log (Real.log T) / V) ^ ⌊V⌋₊ := pow_le_pow_left₀ hq0 hq1 _
      _ ≤ Real.exp ((V - 1) * Real.log (Real.log (Real.log T) / V)) :=
          pow_le_exp_of_le_one (div_pos hu0 hV0) ((div_le_one hV0).mpr R.hVu) hk_ge
      _ ≤ _ := Real.exp_le_exp.mpr (expo_a hu1 R.hVu)
  exact key.trans (mul_le_mul_of_nonneg_left hpow hCT)

lemma count_shell {C K T V : ℝ} (hC : 1 ≤ C) (hLS : LSProp C)
    (hK1 : 1 ≤ K) (hKd : 10 + 20 * Cd ≤ K) (hK800 : 800 ≤ K) (R : Regime K T V)
    (N : Finset ℕ) (hN : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ BadShell T V n) :
    (N.card : ℝ) ≤ C * T * Real.log T ^ 2 *
      Real.exp (-(V * Real.log (V / Real.log (Real.log T))) + 800 * V + Real.log V) := by
  obtain ⟨hV0, hlogx, hL4, hx5, hxk, hk1, hKV⟩ := xlen_facts hK1 R
  have hu1 := R.hu1
  have hCd := Cd_nonneg
  have hVL : V * (Real.log T / V) = Real.log T := mul_div_cancel₀ _ hV0.ne'
  obtain ⟨L, hLd⟩ : ∃ L, L = Real.log T / V := ⟨_, rfl⟩
  rw [← hLd] at hlogx hL4 hVL
  have hL0 : 0 < L := by linarith
  have hlog4 : Real.log 4 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  have hA : ∑ p ∈ primesUpTo (xlen T V), ‖dcoef (xlen T V) p‖ ^ 2 ≤ 2 * L ^ 2 := by
    have h := sum_norm_dcoef_le (by linarith : (2 : ℝ) ≤ xlen T V)
    rw [hlogx] at h
    calc ∑ p ∈ primesUpTo (xlen T V), ‖dcoef (xlen T V) p‖ ^ 2
        ≤ L * (L + Real.log 4) := h
      _ ≤ L * (L + L) := mul_le_mul_of_nonneg_left (by linarith) hL0.le
      _ = 2 * L ^ 2 := by ring
  have hthr : L / 2 + Cd ≤ V * L / 20 := by
    have h1 := mul_le_mul_of_nonneg_right (hKd.trans hKV) hL0.le
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ L) hCd
    nlinarith
  have hθ : 0 < V * L / 20 := by positivity
  have hN' : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ ∃ τ : ℝ, |τ - n| ≤ 2 ∧
      V * L / 20 ≤ ‖∑ p ∈ primesUpTo (xlen T V), dcoef (xlen T V) p
            * (p : ℂ) ^ (-((τ : ℂ) * Complex.I))‖ := by
    intro n hn
    obtain ⟨h1, h2, t, ht1, ht2, hbad⟩ := hN n hn
    push Not at hbad
    obtain ⟨c, hc, hbig⟩ := hbad
    rw [abs_le] at hc
    refine ⟨h1, h2, c, by rw [abs_le]; constructor <;> linarith, ?_⟩
    have hsl := dpoly_split (by linarith : (2 : ℝ) ≤ xlen T V) c
    rw [hlogx] at hsl
    rw [← hVL] at hbig
    linarith
  have key := count_le hC hLS R.hT3 (by linarith : (2 : ℝ) ≤ xlen T V) hk1 hxk
    (dcoef (xlen T V)) hA hθ N hN'
  have hk_le : ((⌊V⌋₊ : ℕ) : ℝ) ≤ V := Nat.floor_le hV0.le
  have hk_ge : V - 1 ≤ ((⌊V⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one V; linarith
  have hq0 : 0 ≤ ((⌊V⌋₊ : ℕ) : ℝ) * (2 * L ^ 2) / (V * L / 20) ^ 2 := by positivity
  have hq1 := q_shell hV0 hL0 hk_le
  have hV800 : 800 ≤ V := hK800.trans hKV
  have hCT : 0 ≤ C * T * Real.log T ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith [R.hT3])) (sq_nonneg _)
  have hpow : (((⌊V⌋₊ : ℕ) : ℝ) * (2 * L ^ 2) / (V * L / 20) ^ 2) ^ ⌊V⌋₊
      ≤ Real.exp (-(V * Real.log (V / Real.log (Real.log T))) + 800 * V + Real.log V) := by
    calc (((⌊V⌋₊ : ℕ) : ℝ) * (2 * L ^ 2) / (V * L / 20) ^ 2) ^ ⌊V⌋₊
        ≤ (800 / V) ^ ⌊V⌋₊ := pow_le_pow_left₀ hq0 hq1 _
      _ ≤ Real.exp ((V - 1) * Real.log (800 / V)) :=
          pow_le_exp_of_le_one (div_pos (by norm_num) hV0) ((div_le_one hV0).mpr hV800) hk_ge
      _ ≤ _ := Real.exp_le_exp.mpr (expo_b hu1 hV800)
  exact key.trans (mul_le_mul_of_nonneg_left hpow hCT)

lemma count_core {C K T V : ℝ} (hC : 1 ≤ C) (hLS : LSProp C)
    (hK1 : 1 ≤ K) (hKd : 16 * (1 + Cd) ≤ K) (R : Regime K T V)
    (N : Finset ℕ) (hN : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ BadCore T V n) :
    (N.card : ℝ) ≤ C * T * Real.log T ^ 2 *
      Real.exp (-(V * Real.log (V / Real.log (Real.log T)))
        + 2 * V * Real.log (Real.log V) + 2049 * V + Real.log V) := by
  obtain ⟨hV0, -, hL4, -, -, -, hKV⟩ := xlen_facts hK1 R
  have hu1 := R.hu1
  have hCd := Cd_nonneg
  have hT0 : 0 < T := by linarith [R.hT3]
  have hlv1 : 1 ≤ Real.log V := hK1.trans R.hK
  have hlv0 : 0 < Real.log V := by linarith
  have hVL : V * (Real.log T / V) = Real.log T := mul_div_cancel₀ _ hV0.ne'
  have hlogy : Real.log (ylen T V) = (1 + 1 / Real.log V) * (Real.log T / V) := by
    unfold ylen; rw [Real.log_exp]
  have hye : ylen T V = Real.exp ((1 + 1 / Real.log V) * (Real.log T / V)) := rfl
  obtain ⟨L, hLd⟩ : ∃ L, L = Real.log T / V := ⟨_, rfl⟩
  rw [← hLd] at hlogy hL4 hVL hye
  obtain ⟨lv, hlvd⟩ : ∃ lv, lv = Real.log V := ⟨_, rfl⟩
  have hKlv := R.hKV
  rw [← hlvd] at hlogy hlv1 hlv0 hye hKlv
  have hL0 : 0 < L := by linarith
  have hη0 : 0 < 1 / lv := one_div_pos.mpr hlv0
  have hη1 : 1 / lv ≤ 1 := by rw [div_le_one hlv0]; exact hlv1
  have hden : 0 < 1 + 1 / lv := by linarith
  have hlogy1 : L ≤ Real.log (ylen T V) := by rw [hlogy]; nlinarith [mul_pos hη0 hL0]
  have hlogy2 : Real.log (ylen T V) ≤ 2 * L := by
    rw [hlogy]; exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
  have hy2 : 2 ≤ ylen T V := by
    have h := Real.add_one_le_exp ((1 + 1 / lv) * L)
    rw [hye]; rw [hlogy] at hlogy1; linarith
  have hlog4 : Real.log 4 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  have hlog4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hA : ∑ p ∈ primesUpTo (ylen T V), ‖dcoef (ylen T V) p‖ ^ 2 ≤ 8 * L ^ 2 := by
    have h := sum_norm_dcoef_le hy2
    calc ∑ p ∈ primesUpTo (ylen T V), ‖dcoef (ylen T V) p‖ ^ 2
        ≤ Real.log (ylen T V) * (Real.log (ylen T V) + Real.log 4) := h
      _ ≤ (2 * L) * (2 * L + 2 * L) :=
          mul_le_mul hlogy2 (by linarith) (by linarith) (by linarith)
      _ = 8 * L ^ 2 := by ring
  -- the exponent k
  have hr2 : V / 2 ≤ V / (1 + 1 / lv) :=
    div_le_div_of_nonneg_left hV0.le hden (by linarith)
  have hrV : V / (1 + 1 / lv) ≤ V := div_le_self hV0.le (by linarith)
  have hV16 : 16 ≤ V := by nlinarith
  have hr0 : 0 ≤ V / (1 + 1 / lv) := by linarith
  have hk_le : ((⌊V / (1 + 1 / lv)⌋₊ : ℕ) : ℝ) ≤ V / (1 + 1 / lv) := Nat.floor_le hr0
  have hk_ge : V / (1 + 1 / lv) - 1 ≤ ((⌊V / (1 + 1 / lv)⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (V / (1 + 1 / lv)); linarith
  have hk1 : 1 ≤ ⌊V / (1 + 1 / lv)⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hyk : ylen T V ^ ⌊V / (1 + 1 / lv)⌋₊ ≤ T := by
    rw [hye, ← Real.exp_nat_mul]
    calc Real.exp (((⌊V / (1 + 1 / lv)⌋₊ : ℕ) : ℝ) * ((1 + 1 / lv) * L))
        ≤ Real.exp (V / (1 + 1 / lv) * ((1 + 1 / lv) * L)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_le (by positivity))
      _ = T := by
          have e : V / (1 + 1 / lv) * ((1 + 1 / lv) * L) = V * L := by
            rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
          rw [e, hVL, Real.exp_log hT0]
  -- the threshold
  have hθ : 0 < V * L / (16 * lv) := by positivity
  have hthr : L + Cd ≤ V * L / (16 * lv) := by
    have h16 : 16 * (1 + Cd) * lv ≤ V :=
      (mul_le_mul_of_nonneg_right hKd hlv0.le).trans hKlv
    have h1 : (1 + Cd) * L ≤ V * L / (16 * lv) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right h16 hL0.le
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ L) hCd
    nlinarith
  have hN' : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧ ∃ τ : ℝ, |τ - n| ≤ 2 ∧
      V * L / (16 * lv) ≤ ‖∑ p ∈ primesUpTo (ylen T V), dcoef (ylen T V) p
            * (p : ℂ) ^ (-((τ : ℂ) * Complex.I))‖ := by
    intro n hn
    obtain ⟨h1, h2, t, ht1, ht2, hbad⟩ := hN n hn
    refine ⟨h1, h2, t, by rw [abs_le]; constructor <;> linarith, ?_⟩
    have hsl := dpoly_split hy2 t
    rw [not_le, ← hlvd, ← hVL] at hbad
    have e : V * L / (8 * lv) = 2 * (V * L / (16 * lv)) := by ring
    rw [e] at hbad
    linarith
  have key := count_le hC hLS R.hT3 hy2 hk1 hyk (dcoef (ylen T V)) hA hθ N hN'
  have hq0 : 0 ≤ ((⌊V / (1 + 1 / lv)⌋₊ : ℕ) : ℝ) * (8 * L ^ 2) / (V * L / (16 * lv)) ^ 2 := by
    positivity
  have hq1 := q_core hV0 hL0 hlv0 (hk_le.trans hrV)
  have hq3 : 2048 * lv ^ 2 / V ≤ 1 := by
    rw [div_le_one hV0, hlvd]; exact R.hq
  have hq3' : 0 < 2048 * lv ^ 2 / V := by positivity
  have hCT : 0 ≤ C * T * Real.log T ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hT0.le) (sq_nonneg _)
  have hexp := expo_c hu1 R.hVu (hlvd ▸ hlv1) R.hq
  rw [← hlvd] at hexp
  have hpow : (((⌊V / (1 + 1 / lv)⌋₊ : ℕ) : ℝ) * (8 * L ^ 2) / (V * L / (16 * lv)) ^ 2)
        ^ ⌊V / (1 + 1 / lv)⌋₊
      ≤ Real.exp (-(V * Real.log (V / Real.log (Real.log T)))
        + 2 * V * Real.log lv + 2049 * V + lv) := by
    calc (((⌊V / (1 + 1 / lv)⌋₊ : ℕ) : ℝ) * (8 * L ^ 2) / (V * L / (16 * lv)) ^ 2)
          ^ ⌊V / (1 + 1 / lv)⌋₊
        ≤ (2048 * lv ^ 2 / V) ^ ⌊V / (1 + 1 / lv)⌋₊ := pow_le_pow_left₀ hq0 hq1 _
      _ ≤ Real.exp ((V / (1 + 1 / lv) - 1) * Real.log (2048 * lv ^ 2 / V)) :=
          pow_le_exp_of_le_one hq3' hq3 hk_ge
      _ ≤ _ := Real.exp_le_exp.mpr hexp
  rw [← hlvd]
  exact key.trans (mul_le_mul_of_nonneg_left hpow hCT)

end MertensSound.AT
