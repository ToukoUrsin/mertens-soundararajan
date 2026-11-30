/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.FS.Zeta
import MertensSound.FS.Asymp

/-!
# FS: pointwise bounds for the integrand on each kind of piece of the staircase contour
-/

namespace MertensSound.FS

open Real Complex

theorem integral_abs_le {f : ℝ → ℝ} {a b C : ℝ} (hab : |b - a| ≤ 1) (hC : 0 ≤ C)
    (h : ∀ t ∈ Set.uIoc a b, |f t| ≤ C) : |∫ t in a..b, f t| ≤ C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b)
    (C := C) (fun t ht => by rw [Real.norm_eq_abs]; exact h t ht)
  rw [Real.norm_eq_abs] at h1
  calc |∫ t in a..b, f t| ≤ C * |b - a| := h1
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hab hC
    _ = C := mul_one C

theorem scale_le {A E t T : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (hT : 0 < T) (htT : T ≤ t) :
    A / t * E ≤ A * (E / T) := by
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg hA hE) hT htT

/-- The facts about a scale T and a level V in its range. -/
structure PairOK (C T₀ x T V : ℝ) : Prop where
  tok : TOK C T
  hT0 : T₀ ≤ T
  hTpos : 0 < T
  lT2 : Real.log T ≤ 2 * Real.log x
  V1 : Real.log (Real.log T) ^ 2 ≤ V
  V2 : V ≤ Real.log T / Real.log (Real.log T) + 1
  V144 : 144 ≤ V
  V12 : V ≤ Real.log T / 12 + 1

theorem PairOK.V_le_half {C T₀ x T V : ℝ} (h : PairOK C T₀ x T V) (hl : 16 ≤ Real.log x) :
    V ≤ Real.log x / 2 := by
  have h1 := h.V12
  have h2 := h.lT2
  linarith

theorem PairOK.V_le_logT {C T₀ x T V : ℝ} (h : PairOK C T₀ x T V) : V ≤ Real.log T := by
  have h1 := h.V12
  have h2 := h.V144
  linarith

/-- Typical bound with the level V of the pair and the abscissa between levels V and U. -/
theorem gker_between (hRH : RiemannHypothesis) (hKB : KernelBound) {C T₀ : ℝ}
    (hTY : ∀ T V t a : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 → T ≤ t → t ≤ 2 * T → Typical T V t →
      0 < a → a ≤ 1 →
      -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V) - C * V
          - a * Real.log T
        ≤ Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I)‖)
    {x T V t σ U : ℝ} (hx : 1 < x) (hl : 16 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
    (hp : PairOK C T₀ x T V) (htT : T ≤ t) (ht2 : t ≤ 2 * T) (htyp : Typical T V t)
    (h1 : 1 / 2 + V / Real.log x ≤ σ) (h2 : σ ≤ 1 / 2 + U / Real.log x)
    (hU : U ≤ Real.log x / 2) :
    ‖Gker x (hlen x) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 2 * √x / t *
        (Real.exp (V * max 0 (Real.log (Real.log x / Real.log T))
          + 3 * V * Real.log (Real.log V) + C * V) * Real.exp (4 * U)) := by
  have hl0 : 0 < Real.log x := by linarith
  have hσU : (σ - 1 / 2) * Real.log x ≤ U := by
    have : σ - 1 / 2 ≤ U / Real.log x := by linarith
    rwa [le_div_iff₀ hl0] at this
  have hσ32 : σ ≤ 3 / 2 := by
    have : U / Real.log x ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
    linarith
  have hlam := hp.tok.lam
  have hlT2 := hp.lT2
  have hV144 := hp.V144
  have hg := gker_typ hRH hKB hTY hx (by linarith) hh hp.hT0 hp.hTpos (by linarith)
    (by linarith) hp.V1 hp.V2 (by linarith) htT ht2 htyp h1 hσ32
  refine le_trans hg ?_
  have ht0 : 0 < t := lt_of_lt_of_le hp.hTpos htT
  rw [← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) ht0.le)
  apply Real.exp_le_exp.mpr
  linarith

/-- Vertical piece at a typical level. -/
theorem vert_typ (hRH : RiemannHypothesis) (hKB : KernelBound) {C T₀ : ℝ}
    (hTY : ∀ T V t a : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 → T ≤ t → t ≤ 2 * T → Typical T V t →
      0 < a → a ≤ 1 →
      -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V) - C * V
          - a * Real.log T
        ≤ Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I)‖)
    {x T V t : ℝ} (hx : 1 < x) (hl : 16 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
    (hp : PairOK C T₀ x T V) (htT : T ≤ t) (ht2 : t ≤ 2 * T) (htyp : Typical T V t) :
    ‖Gker x (hlen x) (((1 / 2 + V / Real.log x : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 2 * √x * (Efun (C + 4) x T V / T) := by
  have hg := gker_between hRH hKB hTY hx hl hh hp htT ht2 htyp le_rfl le_rfl (hp.V_le_half hl)
  refine le_trans hg ?_
  have hE : Real.exp (V * max 0 (Real.log (Real.log x / Real.log T))
      + 3 * V * Real.log (Real.log V) + C * V) * Real.exp (4 * V) = Efun (C + 4) x T V := by
    unfold Efun; rw [← Real.exp_add]; congr 1; ring
  rw [hE]
  exact scale_le (by positivity) (Efun_pos _ _ _ _).le hp.hTpos htT

/-- Horizontal connector between two typical levels. -/
theorem hor_typ (hRH : RiemannHypothesis) (hKB : KernelBound) {C T₀ : ℝ} (hC : 0 ≤ C)
    (hTY : ∀ T V t a : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 → T ≤ t → t ≤ 2 * T → Typical T V t →
      0 < a → a ≤ 1 →
      -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V) - C * V
          - a * Real.log T
        ≤ Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I)‖)
    {x T T' V V' t u : ℝ} (hx : 1 < x) (hl : 16 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
    (hp : PairOK C T₀ x T V) (hp' : PairOK C T₀ x T' V') (hTT : T' ≤ T) (hT2 : T ≤ 2 * T')
    (htT : T ≤ t) (ht2 : t ≤ 2 * T') (htyp : Typical T V t) (htyp' : Typical T' V' t)
    (hu : u ∈ Set.uIoc (1 / 2 + V' / Real.log x) (1 / 2 + V / Real.log x)) :
    ‖Gker x (hlen x) ((u : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 3 * √x * (Efun (C + 4) x T' V' / T' + Efun (C + 4) x T V / T) := by
  have hl0 : 0 < Real.log x := by linarith
  have hE' := Efun_pos (C + 4) x T' V'
  have hE := Efun_pos (C + 4) x T V
  have hA3 : 0 ≤ Real.exp 3 * √x := by positivity
  have hA2 : 0 ≤ Real.exp 2 * √x := by positivity
  have h23 : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
  have ht0 : 0 < t := lt_of_lt_of_le hp.hTpos htT
  have hV144 := hp.V144
  have hV'144 := hp'.V144
  rcases le_total V V' with hVV | hVV
  · have hle : 1 / 2 + V / Real.log x ≤ 1 / 2 + V' / Real.log x := by
      have := div_le_div_of_nonneg_right hVV hl0.le
      linarith
    rw [Set.uIoc_of_ge hle, Set.mem_Ioc] at hu
    have hg := gker_between hRH hKB hTY hx hl hh hp htT (by linarith) htyp hu.1.le hu.2
      (hp'.V_le_half hl)
    have hexp : Real.exp (V * max 0 (Real.log (Real.log x / Real.log T))
        + 3 * V * Real.log (Real.log V) + C * V) * Real.exp (4 * V') ≤ Efun (C + 4) x T' V' := by
      unfold Efun
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have a1 : V * max 0 (Real.log (Real.log x / Real.log T))
          ≤ V' * max 0 (Real.log (Real.log x / Real.log T')) :=
        mul_le_mul hVV (lam_mono hl0 hp'.tok.lam hp'.hTpos hTT) (le_max_left _ _) (by linarith)
      have a2 := vll_mono (by linarith : (3 : ℝ) ≤ V) hVV
      have a3 : C * V ≤ C * V' := mul_le_mul_of_nonneg_left hVV hC
      linarith
    calc ‖Gker x (hlen x) ((u : ℂ) + (t : ℂ) * I)‖
        ≤ Real.exp 2 * √x / t * (Real.exp (V * max 0 (Real.log (Real.log x / Real.log T))
          + 3 * V * Real.log (Real.log V) + C * V) * Real.exp (4 * V')) := hg
      _ ≤ Real.exp 2 * √x / t * Efun (C + 4) x T' V' :=
          mul_le_mul_of_nonneg_left hexp (div_nonneg hA2 ht0.le)
      _ ≤ Real.exp 2 * √x * (Efun (C + 4) x T' V' / T') :=
          scale_le hA2 hE'.le hp'.hTpos (by linarith)
      _ ≤ Real.exp 3 * √x * (Efun (C + 4) x T' V' / T') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h23 (Real.sqrt_nonneg x))
            (div_nonneg hE'.le hp'.hTpos.le)
      _ ≤ Real.exp 3 * √x * (Efun (C + 4) x T' V' / T' + Efun (C + 4) x T V / T) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg hE.le hp.hTpos.le)) hA3
  · have hle : 1 / 2 + V' / Real.log x ≤ 1 / 2 + V / Real.log x := by
      have := div_le_div_of_nonneg_right hVV hl0.le
      linarith
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hu
    have hg := gker_between hRH hKB hTY hx hl hh hp' (by linarith) ht2 htyp' hu.1.le hu.2
      (hp.V_le_half hl)
    have hexp : Real.exp (V' * max 0 (Real.log (Real.log x / Real.log T'))
        + 3 * V' * Real.log (Real.log V') + C * V') * Real.exp (4 * V)
        ≤ Real.exp 1 * Efun (C + 4) x T V := by
      unfold Efun
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have a0 := lam_shift hl0 hp'.tok.lam hp'.hTpos hTT hT2 (by linarith : (0 : ℝ) ≤ V')
        hp'.V_le_logT
      have a1 : V' * max 0 (Real.log (Real.log x / Real.log T))
          ≤ V * max 0 (Real.log (Real.log x / Real.log T)) :=
        mul_le_mul_of_nonneg_right hVV (le_max_left _ _)
      have a2 := vll_mono (by linarith : (3 : ℝ) ≤ V') hVV
      have a3 : C * V' ≤ C * V := mul_le_mul_of_nonneg_left hVV hC
      linarith
    calc ‖Gker x (hlen x) ((u : ℂ) + (t : ℂ) * I)‖
        ≤ Real.exp 2 * √x / t * (Real.exp (V' * max 0 (Real.log (Real.log x / Real.log T'))
          + 3 * V' * Real.log (Real.log V') + C * V') * Real.exp (4 * V)) := hg
      _ ≤ Real.exp 2 * √x / t * (Real.exp 1 * Efun (C + 4) x T V) :=
          mul_le_mul_of_nonneg_left hexp (div_nonneg hA2 ht0.le)
      _ = Real.exp 3 * √x / t * Efun (C + 4) x T V := by
          rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]; ring
      _ ≤ Real.exp 3 * √x * (Efun (C + 4) x T V / T) := scale_le hA3 hE.le hp.hTpos htT
      _ ≤ Real.exp 3 * √x * (Efun (C + 4) x T' V' / T' + Efun (C + 4) x T V / T) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (div_nonneg hE'.le hp'.hTpos.le)) hA3

/-- The top segment, at height N ∈ [x², ...), N ∈ [T, 2T], T ≥ x. -/
theorem top_bound (hRH : RiemannHypothesis) (hKB : KernelBound) {C T₀ : ℝ}
    (hTY : ∀ T V t a : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 → T ≤ t → t ≤ 2 * T → Typical T V t →
      0 < a → a ≤ 1 →
      -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V) - C * V
          - a * Real.log T
        ≤ Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I)‖)
    {x T V N u : ℝ} (hx : 1 < x) (hl : 16 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
    (hp : PairOK C T₀ x T V) (hTx : x ≤ T) (hNT1 : T ≤ N) (hNT : N ≤ 2 * T) (hN : x ^ 2 ≤ N)
    (htyp : Typical T V N) (hu1 : 1 / 2 + V / Real.log x ≤ u)
    (hu2 : u ≤ 1 + 1 / Real.log x) :
    ‖Gker x (hlen x) ((u : ℂ) + (N : ℂ) * I)‖ ≤ 2 * Real.exp 4 := by
  have hl0 : 0 < Real.log x := by linarith
  have hx0 : 0 < x := by linarith
  have hV144 := hp.V144
  have hlam := hp.tok.lam
  have hlT2 := hp.lT2
  have hVl : 0 < V / Real.log x := div_pos (by linarith) hl0
  have hinv : 1 / Real.log x ≤ 1 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  have hw := wker_bound2 hKB hx.le (by linarith) (one_le_hlen hx.le (by linarith))
    (hlen_le hx0.le hh) (u := u) (by linarith) hu2 hN
  have hz := inv_zeta_typ hRH hTY hl0 hp.hT0 (by linarith) hp.V1 hp.V2 (by linarith) hNT1 hNT
    htyp hu1 (by linarith)
  have hlxT : Real.log x ≤ Real.log T := Real.log_le_log hx0 hTx
  have hmax : max 0 (Real.log (Real.log x / Real.log T)) = 0 := by
    apply max_eq_left
    apply Real.log_nonpos (div_nonneg hl0.le (by linarith))
    rw [div_le_one (by linarith)]
    exact hlxT
  rw [hmax, mul_zero, zero_add] at hz
  have htop := hp.tok.top V (by linarith) hp.V2
  have h3 : (u - 1 / 2) * Real.log T ≤ Real.log x + 2 := by
    have h4 : (u - 1 / 2) * Real.log T ≤ (1 / 2 + 1 / Real.log x) * (2 * Real.log x) :=
      mul_le_mul (by linarith) hlT2 (by linarith) (by positivity)
    have h5 : (1 / 2 + 1 / Real.log x) * (2 * Real.log x) = Real.log x + 2 := by
      field_simp
    linarith
  have hz' : ‖riemannZeta ((u : ℂ) + (N : ℂ) * I)‖⁻¹ ≤ x ^ 2 := by
    refine le_trans hz ?_
    have hx2 : x ^ 2 = Real.exp (2 * Real.log x) := by
      rw [two_mul, Real.exp_add, Real.exp_log hx0]; ring
    rw [hx2]
    apply Real.exp_le_exp.mpr
    linarith
  rw [norm_Gker]
  have hx2pos : 0 < x ^ 2 := by positivity
  calc ‖wker x (hlen x) ((u : ℂ) + (N : ℂ) * I)‖ * ‖riemannZeta ((u : ℂ) + (N : ℂ) * I)‖⁻¹
      ≤ (2 * Real.exp 4 / x ^ 2) * x ^ 2 := mul_le_mul hw hz' (by positivity) (by positivity)
    _ = 2 * Real.exp 4 := div_mul_cancel₀ _ hx2pos.ne'

/-- Vertical piece below N0 (crude). -/
theorem vert_crude (hRH : RiemannHypothesis) (hKB : KernelBound) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hLB : ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
      -(Cb * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)))
        ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖)
    {x t M : ℝ} (hx : 1 < x) (hl : 16 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
    (ht0 : 0 ≤ t) (ht : t ≤ M) :
    ‖Gker x (hlen x) (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      2 * Real.exp 3 * √x * Real.exp (Cb * Real.log (M + 3) * Real.log (3 * Real.log x)) := by
  have hl0 : 0 < Real.log x := by linarith
  have hinv : 1 / Real.log x ≤ 1 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  have hinv0 : 0 < 1 / Real.log x := by positivity
  have hs1 : ((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [re_mk, Complex.one_re] at h'
    linarith
  have hg := gker_crude hRH hKB hCb hLB hx (by linarith) hh (σ := 1 / 2 + 1 / Real.log x)
    (t := t) (M := M) le_rfl (by linarith) (by rw [abs_of_nonneg ht0]; exact ht) hs1
  refine le_trans hg ?_
  have he : (1 / 2 + 1 / Real.log x - 1 / 2) * Real.log x = 1 := by field_simp; ring
  rw [he]
  have hnorm : 1 / 2 ≤ ‖((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have := abs_re_le_norm_mk (1 / 2 + 1 / Real.log x) t
    rw [abs_of_pos (by linarith)] at this
    linarith
  have hA : 0 ≤ Real.exp 2 * √x * Real.exp 1 := by positivity
  have hdiv : Real.exp 2 * √x * Real.exp 1 / ‖((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I‖
      ≤ Real.exp 2 * √x * Real.exp 1 / (1 / 2) :=
    div_le_div_of_nonneg_left hA (by norm_num) hnorm
  have h3 : Real.exp 2 * √x * Real.exp 1 / (1 / 2) = 2 * Real.exp 3 * √x := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]; ring
  rw [h3] at hdiv
  exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le

/-- Horizontal connector at height N0 (crude). -/
theorem hor_crude (hRH : RiemannHypothesis) (hKB : KernelBound) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hLB : ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
      -(Cb * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)))
        ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖)
    {x u t V M : ℝ} (hx : 1 < x) (hl : 16 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
    (ht1 : 1 ≤ t) (ht : t ≤ M) (hu1 : 1 / 2 + 1 / Real.log x ≤ u)
    (hu2 : u ≤ 1 / 2 + V / Real.log x) (hV : V ≤ Real.log x / 2) :
    ‖Gker x (hlen x) ((u : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 2 * √x * Real.exp V
        * Real.exp (Cb * Real.log (M + 3) * Real.log (3 * Real.log x)) := by
  have hl0 : 0 < Real.log x := by linarith
  have hu32 : u ≤ 3 / 2 := by
    have : V / Real.log x ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
    linarith
  have hs1 : (u : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    rw [im_mk, Complex.one_im] at h'
    linarith
  have hg := gker_crude hRH hKB hCb hLB hx (by linarith) hh (σ := u) (t := t) (M := M) hu1 hu32
    (by rw [abs_of_nonneg (by linarith)]; exact ht) hs1
  refine le_trans hg ?_
  have huV : (u - 1 / 2) * Real.log x ≤ V := by
    have : u - 1 / 2 ≤ V / Real.log x := by linarith
    rwa [le_div_iff₀ hl0] at this
  have hnorm : 1 ≤ ‖(u : ℂ) + (t : ℂ) * I‖ := by
    have := abs_le_norm_mk u t
    rw [abs_of_pos (by linarith)] at this
    linarith
  have hA : 0 ≤ Real.exp 2 * √x * Real.exp ((u - 1 / 2) * Real.log x) := by positivity
  have hdiv : Real.exp 2 * √x * Real.exp ((u - 1 / 2) * Real.log x) / ‖(u : ℂ) + (t : ℂ) * I‖
      ≤ Real.exp 2 * √x * Real.exp V := by
    calc Real.exp 2 * √x * Real.exp ((u - 1 / 2) * Real.log x) / ‖(u : ℂ) + (t : ℂ) * I‖
        ≤ Real.exp 2 * √x * Real.exp ((u - 1 / 2) * Real.log x) / 1 :=
          div_le_div_of_nonneg_left hA (by norm_num) hnorm
      _ = Real.exp 2 * √x * Real.exp ((u - 1 / 2) * Real.log x) := div_one _
      _ ≤ Real.exp 2 * √x * Real.exp V :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huV) (by positivity)
  exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le

end MertensSound.FS
