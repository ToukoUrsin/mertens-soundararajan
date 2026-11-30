/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.FS.Defs

/-!
# FS: the "for T large / for x large" real-analysis facts
-/

namespace MertensSound.FS

open Real Filter

/-- The facts about a (large) scale T used in the assembly. -/
structure TOK (C T : ℝ) : Prop where
  lam : 1 ≤ Real.log T
  mu : 12 ≤ Real.log (Real.log T)
  cube : Real.log (Real.log T) ^ 2 ≤ Real.log T / Real.log (Real.log T)
  top : ∀ V : ℝ, 3 ≤ V → V ≤ Real.log T / Real.log (Real.log T) + 1 →
    2 + 3 * V * Real.log (Real.log V) + C * V ≤ Real.log T / 2

theorem tok_aux {C lam mu : ℝ} (hlam : 1 ≤ lam) (h12 : 12 ≤ mu) (hexp : mu ^ 3 ≤ lam)
    (hlog : |Real.log mu| ≤ 1 / 100 * |mu|) (hC : 20 * |C| ≤ mu) (hmulam : mu = Real.log lam) :
    mu ^ 2 ≤ lam / mu ∧ ∀ V : ℝ, 3 ≤ V → V ≤ lam / mu + 1 →
      2 + 3 * V * Real.log (Real.log V) + C * V ≤ lam / 2 := by
  have hlam0 : 0 < lam := by linarith
  have hmu0 : 0 < mu := by linarith
  have hcube : mu ^ 2 ≤ lam / mu := by rw [le_div_iff₀ hmu0]; nlinarith
  refine ⟨hcube, fun V hV3 hV => ?_⟩
  have h144 : (144 : ℝ) ≤ mu ^ 2 := by nlinarith
  have hVle : V ≤ 2 * (lam / mu) := by linarith
  have hVmu : V * mu ≤ 2 * lam := by
    have := mul_le_mul_of_nonneg_right hVle hmu0.le
    rwa [mul_assoc, div_mul_cancel₀ _ hmu0.ne'] at this
  have hdiv12 : lam / mu ≤ lam / 12 := div_le_div_of_nonneg_left hlam0.le (by norm_num) h12
  have hVlam : V ≤ lam := by linarith
  have hV0 : 0 < V := by linarith
  have hlogV0 : 0 < Real.log V := Real.log_pos (by linarith)
  have hlogV : Real.log V ≤ mu := by rw [hmulam]; exact Real.log_le_log hV0 hVlam
  have hll : Real.log (Real.log V) ≤ mu / 100 := by
    calc Real.log (Real.log V) ≤ Real.log mu := Real.log_le_log hlogV0 hlogV
      _ ≤ |Real.log mu| := le_abs_self _
      _ ≤ 1 / 100 * |mu| := hlog
      _ = mu / 100 := by rw [abs_of_pos hmu0]; ring
  have hCV : C * V ≤ mu / 20 * V := by
    have : C ≤ mu / 20 := by have := le_abs_self C; linarith
    exact mul_le_mul_of_nonneg_right this hV0.le
  have h3 : 3 * V * Real.log (Real.log V) ≤ 3 * V * (mu / 100) :=
    mul_le_mul_of_nonneg_left hll (by linarith)
  have hlam1 : (144 : ℝ) ≤ lam := by linarith
  nlinarith

theorem eventually_TOK (C : ℝ) : ∀ᶠ T in atTop, TOK C T := by
  have hmu : ∀ᶠ μ : ℝ in atTop, 12 ≤ μ ∧ μ ^ 3 ≤ Real.exp μ ∧
      ‖Real.log μ‖ ≤ (1 / 100 : ℝ) * ‖id μ‖ ∧ 20 * |C| ≤ μ := by
    have h1 := (Real.tendsto_exp_div_pow_atTop 3).eventually_ge_atTop 1
    have h2 := Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / 100 by norm_num)
    filter_upwards [eventually_ge_atTop (12 : ℝ), h1, h2, eventually_ge_atTop (20 * |C|)]
      with μ a b c d
    refine ⟨a, ?_, c, d⟩
    have hpos : (0 : ℝ) < μ ^ 3 := pow_pos (by linarith) 3
    rwa [le_div_iff₀ hpos, one_mul] at b
  have hLL : Tendsto (fun T : ℝ => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hLL.eventually hmu, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hlam
  obtain ⟨h12, hexp, hlog, hC⟩ := hT
  have hlam0 : 0 < Real.log T := by linarith
  rw [Real.exp_log hlam0] at hexp
  simp only [Real.norm_eq_abs, id] at hlog
  obtain ⟨hc, ht⟩ := tok_aux hlam h12 hexp hlog hC rfl
  exact ⟨hlam, h12, hc, ht⟩

theorem TOK.lohi {C T : ℝ} (h : TOK C T) : Vlo T ≤ Vhi T := Nat.ceil_mono h.cube

theorem TOK.div_nonneg {C T : ℝ} (h : TOK C T) : 0 ≤ Real.log T / Real.log (Real.log T) :=
  le_trans (sq_nonneg _) h.cube

theorem TOK.div_le {C T : ℝ} (h : TOK C T) :
    Real.log T / Real.log (Real.log T) ≤ Real.log T / 12 :=
  div_le_div_of_nonneg_left (by linarith [h.lam]) (by norm_num) h.mu

theorem TOK.level_facts {C T : ℝ} (h : TOK C T) {V : ℕ} (h1 : Vlo T ≤ V) (h2 : V ≤ Vhi T) :
    Real.log (Real.log T) ^ 2 ≤ (V : ℝ) ∧ (V : ℝ) ≤ Real.log T / Real.log (Real.log T) + 1 ∧
      144 ≤ (V : ℝ) ∧ (V : ℝ) ≤ Real.log T / 12 + 1 := by
  have a1 : Real.log (Real.log T) ^ 2 ≤ (V : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have a2 : (V : ℝ) ≤ Real.log T / Real.log (Real.log T) + 1 := by
    have h3 := Nat.ceil_lt_add_one h.div_nonneg
    have h4 : (V : ℝ) ≤ (Vhi T : ℝ) := by exact_mod_cast h2
    unfold Vhi at h4
    linarith
  have a3 : (144 : ℝ) ≤ Real.log (Real.log T) ^ 2 := by nlinarith [h.mu]
  exact ⟨a1, a2, by linarith, by linarith [h.div_le]⟩

/-- Λ_T decreases in T. -/
theorem lam_mono {l T T' : ℝ} (hl : 0 < l) (hT' : 1 ≤ Real.log T') (hT'pos : 0 < T')
    (hTT : T' ≤ T) :
    max 0 (Real.log (l / Real.log T)) ≤ max 0 (Real.log (l / Real.log T')) := by
  have hlTT := Real.log_le_log hT'pos hTT
  have hlT : 0 < Real.log T := by linarith
  exact max_le_max le_rfl (Real.log_le_log (div_pos hl hlT)
    (div_le_div_of_nonneg_left hl.le (by linarith) hlTT))

/-- Passing from T' to T ∈ [T', 2T'] costs at most 1 in V·Λ. -/
theorem lam_shift {l T T' V : ℝ} (hl : 0 < l) (hT' : 1 ≤ Real.log T') (hT'pos : 0 < T')
    (hTT : T' ≤ T) (hT2 : T ≤ 2 * T') (hV0 : 0 ≤ V) (hV : V ≤ Real.log T') :
    V * max 0 (Real.log (l / Real.log T')) ≤ V * max 0 (Real.log (l / Real.log T)) + 1 := by
  have hlT' : 0 < Real.log T' := by linarith
  have hlTT : Real.log T' ≤ Real.log T := Real.log_le_log hT'pos hTT
  have hlT : 0 < Real.log T := by linarith
  have hlT2 : Real.log T ≤ Real.log 2 + Real.log T' := by
    have := Real.log_le_log (by linarith) hT2
    rwa [Real.log_mul (by norm_num) hT'pos.ne'] at this
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : Real.log (l / Real.log T')
      = Real.log (l / Real.log T) + Real.log (Real.log T / Real.log T') := by
    rw [Real.log_div hl.ne' hlT'.ne', Real.log_div hl.ne' hlT.ne',
      Real.log_div hlT.ne' hlT'.ne']
    ring
  have h2 : Real.log (Real.log T / Real.log T') ≤ 1 / Real.log T' := by
    have := Real.log_le_sub_one_of_pos (div_pos hlT hlT')
    have h3 : Real.log T / Real.log T' - 1 ≤ 1 / Real.log T' := by
      rw [div_sub_one hlT'.ne']
      exact div_le_div_of_nonneg_right (by linarith) hlT'.le
    linarith
  have hinv : 0 < 1 / Real.log T' := by positivity
  have h4 : max 0 (Real.log (l / Real.log T'))
      ≤ max 0 (Real.log (l / Real.log T)) + 1 / Real.log T' := by
    apply max_le
    · have := le_max_left 0 (Real.log (l / Real.log T)); linarith
    · have := le_max_right 0 (Real.log (l / Real.log T)); linarith
  have h5 : V * (1 / Real.log T') ≤ 1 := by
    rw [mul_one_div, div_le_one hlT']; exact hV
  nlinarith [mul_le_mul_of_nonneg_left h4 hV0]

/-- V log log V is increasing for V ≥ 3. -/
theorem vll_mono {V W : ℝ} (hV : 3 ≤ V) (hVW : V ≤ W) :
    V * Real.log (Real.log V) ≤ W * Real.log (Real.log W) := by
  have h1 : 1 ≤ Real.log V := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have h2 : Real.log V ≤ Real.log W := Real.log_le_log (by linarith) hVW
  have h3 : 0 ≤ Real.log (Real.log V) := Real.log_nonneg h1
  have h4 : Real.log (Real.log V) ≤ Real.log (Real.log W) := Real.log_le_log (by linarith) h2
  exact mul_le_mul hVW h4 h3 (by linarith)

theorem logT_bounds {x T : ℝ} (h1 : Real.exp (√(Real.log x)) ≤ T) (h2 : T ≤ x ^ 2) :
    √(Real.log x) ≤ Real.log T ∧ Real.log T ≤ 2 * Real.log x := by
  have hT : 0 < T := lt_of_lt_of_le (Real.exp_pos _) h1
  constructor
  · have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  · have := Real.log_le_log hT h2
    rwa [Real.log_pow, Nat.cast_ofNat] at this

/-- The bottom level contributes at most exp(√(log x)(log log x)^13). -/
theorem Efun_lo {C₂ x T : ℝ} (hl : 1 ≤ Real.log x) (hL2 : 2 ≤ Real.log (Real.log x))
    (hLC : C₂ ≤ Real.log (Real.log x)) (hT1 : √(Real.log x) ≤ Real.log T)
    (hT2 : Real.log T ≤ 2 * Real.log x) (hmu : 12 ≤ Real.log (Real.log T)) :
    Efun C₂ x T (Vlo T) ≤ Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13) := by
  unfold Efun
  apply Real.exp_le_exp.mpr
  have hV1 : Real.log (Real.log T) ^ 2 ≤ (Vlo T : ℝ) := Nat.le_ceil _
  have hV2 : (Vlo T : ℝ) < Real.log (Real.log T) ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  generalize (Vlo T : ℝ) = V at *
  have hl0 : 0 < Real.log x := by linarith
  have hsq : 1 ≤ √(Real.log x) := Real.one_le_sqrt.mpr hl
  have hlT0 : 0 < Real.log T := by linarith
  have hmuL : Real.log (Real.log T) ≤ Real.log (Real.log x) + 1 := by
    calc Real.log (Real.log T) ≤ Real.log (2 * Real.log x) := Real.log_le_log hlT0 hT2
      _ = Real.log 2 + Real.log (Real.log x) := Real.log_mul (by norm_num) hl0.ne'
      _ ≤ Real.log (Real.log x) + 1 := by have := Real.log_two_lt_d9; linarith
  have hLam : max 0 (Real.log (Real.log x / Real.log T)) ≤ Real.log (Real.log x) := by
    apply max_le (by linarith)
    apply Real.log_le_log (div_pos hl0 hlT0)
    rw [div_le_iff₀ hlT0]; nlinarith
  generalize Real.log (Real.log x / Real.log T) = q at *
  generalize Real.log (Real.log T) = mu at *
  generalize Real.log (Real.log x) = L at *
  generalize √(Real.log x) = r at *
  have hmusq : mu ^ 2 ≤ (L + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hmuL 2
  have hLL : 2 * L ≤ L ^ 2 := by nlinarith
  have hV3 : V ≤ 3 * L ^ 2 := by nlinarith
  have hV144 : 144 ≤ V := by nlinarith
  have hV0 : 0 ≤ V := by linarith
  have hlogV : Real.log V ≤ V - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogV0 : 0 < Real.log V := Real.log_pos (by linarith)
  have hll : Real.log (Real.log V) ≤ V := by
    have := Real.log_le_sub_one_of_pos hlogV0; linarith
  have hL0 : 0 ≤ L := by linarith
  have e1 : V * max 0 q ≤ V * L := mul_le_mul_of_nonneg_left hLam hV0
  have e2 : 3 * V * Real.log (Real.log V) ≤ 3 * V * V :=
    mul_le_mul_of_nonneg_left hll (by linarith)
  have e3 : C₂ * V ≤ L * V := mul_le_mul_of_nonneg_right hLC hV0
  have hVV : V * V ≤ (3 * L ^ 2) * (3 * L ^ 2) := mul_le_mul hV3 hV3 hV0 (by positivity)
  have hVL : V * L ≤ (3 * L ^ 2) * L := mul_le_mul_of_nonneg_right hV3 hL0
  have hL3 : 6 * L ^ 3 ≤ 3 * L ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL2) (pow_nonneg hL0 3)]
  have e4 : V * L + 3 * V * V + L * V ≤ 30 * L ^ 4 := by nlinarith
  have e5 : 30 * L ^ 4 ≤ L ^ 13 := by
    have h9 : (2 : ℝ) ^ 9 ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) hL2 9
    have h4 : 0 ≤ L ^ 4 := by positivity
    calc 30 * L ^ 4 ≤ L ^ 9 * L ^ 4 := by nlinarith
      _ = L ^ 13 := by ring
  have e6 : L ^ 13 ≤ r * L ^ 13 := le_mul_of_one_le_left (pow_nonneg hL0 13) hsq
  linarith

/-- Absorbing the crude part. -/
theorem crude_absorb {Cb x : ℝ} (hCb : 0 ≤ Cb) (hl : 1 ≤ Real.log x)
    (hL2 : 2 ≤ Real.log (Real.log x)) (hLb : 2 + 6 * Cb ≤ Real.log (Real.log x)) :
    Real.exp (√(Real.log x) + 1 + Cb * (√(Real.log x) + 2) * Real.log (3 * Real.log x))
      ≤ Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 14) := by
  apply Real.exp_le_exp.mpr
  have hr : 1 ≤ √(Real.log x) := Real.one_le_sqrt.mpr hl
  have h3 : Real.log (3 * Real.log x) ≤ 2 * Real.log (Real.log x) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    linarith
  have h30 : 0 ≤ Real.log (3 * Real.log x) := Real.log_nonneg (by linarith)
  generalize Real.log (3 * Real.log x) = w at *
  generalize Real.log (Real.log x) = L at *
  generalize √(Real.log x) = r at *
  have hL0 : 0 ≤ L := by linarith
  have e1 : Cb * (r + 2) * w ≤ Cb * (3 * r) * (2 * L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCb) h3 h30
      (mul_nonneg hCb (by linarith))
  have e2 : 2 + 6 * Cb * L ≤ L ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hLb hL0]
  have e3 : L ^ 2 ≤ L ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e4 : r * (2 + 6 * Cb * L) ≤ r * L ^ 14 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- Absorbing the polylogarithmic factor of the block sums. -/
theorem block_absorb {x : ℝ} (hl : 1 ≤ Real.log x) (hL2 : 2 ≤ Real.log (Real.log x)) :
    Real.log x ^ 2 * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13)
      ≤ Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 14) := by
  have hl0 : 0 < Real.log x := by linarith
  have hr : 1 ≤ √(Real.log x) := Real.one_le_sqrt.mpr hl
  have hsq : Real.log x ^ 2 = Real.exp (2 * Real.log (Real.log x)) := by
    rw [two_mul, Real.exp_add, Real.exp_log hl0]; ring
  rw [hsq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  generalize Real.log (Real.log x) = L at *
  generalize √(Real.log x) = r at *
  have hL0 : 0 ≤ L := by linarith
  have h12 : (4096 : ℝ) ≤ L ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 12
    norm_num at this
    exact this
  have h13 : 0 ≤ L ^ 13 := pow_nonneg hL0 13
  have hL13 : 2 * L ≤ L ^ 13 := by
    have := mul_le_mul_of_nonneg_left h12 hL0
    have e : L * L ^ 12 = L ^ 13 := by ring
    nlinarith
  have e1 : r * L ^ 13 * 2 ≤ r * L ^ 13 * L :=
    mul_le_mul_of_nonneg_left hL2 (mul_nonneg (by linarith) h13)
  have e2 : L ^ 13 ≤ r * L ^ 13 := le_mul_of_one_le_left h13 hr
  have e3 : r * L ^ 14 = r * L ^ 13 * L := by ring
  linarith

theorem eventually_hh : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ √x := by
  have h1 := (Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 4
  have h2 : Tendsto (fun x : ℝ => Real.log x / 2) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  filter_upwards [h2.eventually h1, eventually_gt_atTop 1] with x hx hx1
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hpos : (0 : ℝ) < (Real.log x / 2) ^ 2 := pow_pos (by linarith) 2
  have hx' : 4 ≤ Real.exp (Real.log x / 2) / (Real.log x / 2) ^ 2 := hx
  rw [le_div_iff₀ hpos] at hx'
  have : Real.exp (Real.log x / 2) = √x := by rw [Real.exp_half, Real.exp_log (by linarith)]
  rw [this] at hx'
  nlinarith

theorem exists_pow_two {y : ℝ} (hy : 0 ≤ y) :
    ∃ j : ℕ, Real.exp y ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 2 * Real.exp y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ∀ j : ℕ, (2 : ℝ) ^ j = Real.exp (j * Real.log 2) := fun j => by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine ⟨⌈y / Real.log 2⌉₊, ?_, ?_⟩
  · rw [hpow]
    apply Real.exp_le_exp.mpr
    have := Nat.le_ceil (y / Real.log 2)
    rwa [div_le_iff₀ hlog2] at this
  · rw [hpow]
    have h1 := Nat.ceil_lt_add_one (div_nonneg hy hlog2.le)
    have h2 : (⌈y / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ y + Real.log 2 := by
      have := mul_le_mul_of_nonneg_right h1.le hlog2.le
      rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
    calc Real.exp ((⌈y / Real.log 2⌉₊ : ℝ) * Real.log 2) ≤ Real.exp (y + Real.log 2) :=
          Real.exp_le_exp.mpr h2
      _ = 2 * Real.exp y := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring

end MertensSound.FS
