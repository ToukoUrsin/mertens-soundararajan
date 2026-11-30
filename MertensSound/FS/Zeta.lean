/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import ZetaMoments.ZeroBasics
import MertensSound.FS.Kernel

/-!
# FS: pointwise bounds for Gker = wker / ζ (crude and typical)
-/

namespace MertensSound.FS

open Real Complex ZetaMoments

theorem crude_normalize (hLB : LowerBoundCrude) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
      -(Cb * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)))
        ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨C, hC⟩ := hLB
  refine ⟨max C 0, le_max_right _ _, fun σ t h1 h2 h3 => le_trans ?_ (hC σ t h1 h2 h3)⟩
  have hA : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by have := abs_nonneg t; linarith)
  have hB : 0 ≤ Real.log (3 / (σ - 1 / 2)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have : C * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2))
      ≤ max C 0 * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) hB
  linarith

theorem typ_normalize (hTY : TypicalLower) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T V t a : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 → T ≤ t → t ≤ 2 * T → Typical T V t →
      0 < a → a ≤ 1 →
      -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V) - C * V
          - a * Real.log T
        ≤ Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨C, T₀, h⟩ := hTY
  refine ⟨max C 0, T₀, le_max_right _ _, fun T V t a h1 h2 h3 h4 h5 h6 h7 h8 =>
    le_trans ?_ (h T V t a h1 h2 h3 h4 h5 h6 h7 h8)⟩
  have hV : 0 ≤ V := le_trans (sq_nonneg _) h2
  have : C * V ≤ max C 0 * V := mul_le_mul_of_nonneg_right (le_max_left _ _) hV
  linarith

theorem inv_norm_le_exp {z : ℂ} (hz : z ≠ 0) {b : ℝ} (h : -b ≤ Real.log ‖z‖) :
    ‖z‖⁻¹ ≤ Real.exp b := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : ‖z‖⁻¹ = Real.exp (-Real.log ‖z‖) := by rw [Real.exp_neg, Real.exp_log hpos]
  rw [h1]
  exact Real.exp_le_exp.mpr (by linarith)

theorem norm_Gker (x h : ℝ) (s : ℂ) : ‖Gker x h s‖ = ‖wker x h s‖ * ‖riemannZeta s‖⁻¹ := by
  unfold Gker
  rw [norm_div, div_eq_mul_inv]

theorem zeta_ne_zero_mk (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) (t : ℝ) :
    riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 :=
  riemannZeta_ne_zero_of_half_lt_re hRH (by rw [re_mk]; exact hσ)

/-- Crude bound for 1/|ζ(σ+it)|, σ ≥ 1/2 + 1/l. -/
theorem inv_zeta_crude (hRH : RiemannHypothesis) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hLB : ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
      -(Cb * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)))
        ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖)
    {l σ t M : ℝ} (hl : 1 ≤ l) (ha : 1 / 2 + 1 / l ≤ σ) (ha1 : σ ≤ 3 / 2) (ht : |t| ≤ M)
    (hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖⁻¹
      ≤ Real.exp (Cb * Real.log (M + 3) * Real.log (3 * l)) := by
  have hl0 : 0 < 1 / l := by positivity
  have hσ : 1 / 2 < σ := by linarith
  refine inv_norm_le_exp (zeta_ne_zero_mk hRH hσ t) (le_trans ?_ (hLB σ t hσ (by linarith) hs1))
  have habs := abs_nonneg t
  have hA0 : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith)
  have hA : Real.log (|t| + 3) ≤ Real.log (M + 3) := Real.log_le_log (by linarith) (by linarith)
  have hB0 : 0 ≤ Real.log (3 / (σ - 1 / 2)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hB : Real.log (3 / (σ - 1 / 2)) ≤ Real.log (3 * l) := by
    apply Real.log_le_log (div_pos (by norm_num) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 ≤ l * (σ - 1 / 2) := by
      have h := mul_le_mul_of_nonneg_left (show 1 / l ≤ σ - 1 / 2 by linarith)
        (by linarith : (0 : ℝ) ≤ l)
      rwa [mul_one_div_cancel (by linarith : l ≠ 0)] at h
    nlinarith
  have : Cb * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2))
      ≤ Cb * Real.log (M + 3) * Real.log (3 * l) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA hCb) hB hB0 (mul_nonneg hCb (hA0.trans hA))
  linarith

/-- Bound for 1/|ζ(σ+it)| at a typical point, σ ≥ 1/2 + V/l. -/
theorem inv_zeta_typ (hRH : RiemannHypothesis) {C T₀ : ℝ}
    (hTY : ∀ T V t a : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 → T ≤ t → t ≤ 2 * T → Typical T V t →
      0 < a → a ≤ 1 →
      -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V) - C * V
          - a * Real.log T
        ≤ Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I)‖)
    {l T V t σ : ℝ} (hl : 0 < l) (hT0 : T₀ ≤ T) (hlT : 0 < Real.log T)
    (hV1 : Real.log (Real.log T) ^ 2 ≤ V) (hV2 : V ≤ Real.log T / Real.log (Real.log T) + 1)
    (hV0 : 0 < V) (htT : T ≤ t) (ht2 : t ≤ 2 * T) (htyp : Typical T V t)
    (haV : 1 / 2 + V / l ≤ σ) (ha1 : σ ≤ 3 / 2) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖⁻¹ ≤
      Real.exp (V * max 0 (Real.log (l / Real.log T)) + 3 * V * Real.log (Real.log V) + C * V
        + (σ - 1 / 2) * Real.log T) := by
  have hVl : 0 < V / l := div_pos hV0 hl
  have ha0 : 0 < σ - 1 / 2 := by linarith
  have hσ : 1 / 2 < σ := by linarith
  have h := hTY T V t (σ - 1 / 2) hT0 hV1 hV2 htT ht2 htyp ha0 (by linarith)
  have e : (1 / 2 + (σ - 1 / 2) : ℝ) = σ := by ring
  rw [e] at h
  refine inv_norm_le_exp (zeta_ne_zero_mk hRH hσ t) (le_trans ?_ h)
  have hVal : V ≤ (σ - 1 / 2) * l := by
    have : V / l ≤ σ - 1 / 2 := by linarith
    rwa [div_le_iff₀ hl] at this
  have h1 : V / ((σ - 1 / 2) * Real.log T) ≤ l / Real.log T := by
    rw [div_le_div_iff₀ (mul_pos ha0 hlT) hlT]
    nlinarith
  have h2 : Real.log (V / ((σ - 1 / 2) * Real.log T)) ≤ Real.log (l / Real.log T) :=
    Real.log_le_log (div_pos hV0 (mul_pos ha0 hlT)) h1
  have h3 : max 0 (Real.log (V / ((σ - 1 / 2) * Real.log T)))
      ≤ max 0 (Real.log (l / Real.log T)) := max_le_max le_rfl h2
  have h4 := mul_le_mul_of_nonneg_left h3 hV0.le
  linarith

/-- Crude bound for Gker. -/
theorem gker_crude (hRH : RiemannHypothesis) (hKB : KernelBound) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hLB : ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
      -(Cb * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)))
        ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖)
    {x σ t M : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
    (ha : 1 / 2 + 1 / Real.log x ≤ σ) (ha1 : σ ≤ 3 / 2) (ht : |t| ≤ M)
    (hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1) :
    ‖Gker x (hlen x) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 2 * √x * Real.exp ((σ - 1 / 2) * Real.log x) / ‖(σ : ℂ) + (t : ℂ) * I‖
        * Real.exp (Cb * Real.log (M + 3) * Real.log (3 * Real.log x)) := by
  have hl0 : 0 < 1 / Real.log x := by positivity
  have hw := wker_bound1 hKB hx.le (hlen_pos hx) (hlen_le (by linarith) hh)
    (a := σ - 1 / 2) (s := (σ : ℂ) + (t : ℂ) * I) (by linarith) (by linarith)
    (by rw [re_mk]; ring)
  have hz := inv_zeta_crude hRH hCb hLB hl ha ha1 ht hs1
  rw [norm_Gker]
  exact mul_le_mul hw hz (by positivity) (by positivity)

/-- Bound for Gker at a typical point. -/
theorem gker_typ (hRH : RiemannHypothesis) (hKB : KernelBound) {C T₀ : ℝ}
    (hTY : ∀ T V t a : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 → T ≤ t → t ≤ 2 * T → Typical T V t →
      0 < a → a ≤ 1 →
      -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V) - C * V
          - a * Real.log T
        ≤ Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I)‖)
    {x T V t σ : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
    (hT0 : T₀ ≤ T) (hTpos : 0 < T) (hlT : 0 < Real.log T) (hlT3 : Real.log T ≤ 3 * Real.log x)
    (hV1 : Real.log (Real.log T) ^ 2 ≤ V) (hV2 : V ≤ Real.log T / Real.log (Real.log T) + 1)
    (hV0 : 0 < V) (htT : T ≤ t) (ht2 : t ≤ 2 * T) (htyp : Typical T V t)
    (haV : 1 / 2 + V / Real.log x ≤ σ) (ha1 : σ ≤ 3 / 2) :
    ‖Gker x (hlen x) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 2 * √x / t *
        Real.exp (V * max 0 (Real.log (Real.log x / Real.log T)) + 3 * V * Real.log (Real.log V)
          + C * V + 4 * ((σ - 1 / 2) * Real.log x)) := by
  have hl0 : 0 < Real.log x := by linarith
  have hVl : 0 < V / Real.log x := div_pos hV0 hl0
  have ha0 : 0 < σ - 1 / 2 := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le hTpos htT
  have hts : t ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
    have := abs_le_norm_mk σ t
    rwa [abs_of_pos ht0] at this
  have hw := wker_bound1 hKB hx.le (hlen_pos hx) (hlen_le (by linarith) hh)
    (a := σ - 1 / 2) (s := (σ : ℂ) + (t : ℂ) * I) ha0 (by linarith) (by rw [re_mk]; ring)
  have hz := inv_zeta_typ hRH hTY hl0 hT0 hlT hV1 hV2 hV0 htT ht2 htyp haV ha1
  rw [norm_Gker]
  have hA : 0 ≤ Real.exp 2 * √x * Real.exp ((σ - 1 / 2) * Real.log x) := by positivity
  have hdiv : Real.exp 2 * √x * Real.exp ((σ - 1 / 2) * Real.log x) / ‖(σ : ℂ) + (t : ℂ) * I‖
      ≤ Real.exp 2 * √x * Real.exp ((σ - 1 / 2) * Real.log x) / t :=
    div_le_div_of_nonneg_left hA ht0 hts
  have h3 : (σ - 1 / 2) * Real.log T ≤ 3 * ((σ - 1 / 2) * Real.log x) := by nlinarith
  calc ‖wker x (hlen x) ((σ : ℂ) + (t : ℂ) * I)‖ * ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖⁻¹
      ≤ (Real.exp 2 * √x * Real.exp ((σ - 1 / 2) * Real.log x) / ‖(σ : ℂ) + (t : ℂ) * I‖) *
          Real.exp (V * max 0 (Real.log (Real.log x / Real.log T))
            + 3 * V * Real.log (Real.log V) + C * V + (σ - 1 / 2) * Real.log T) :=
        mul_le_mul hw hz (by positivity) (by positivity)
    _ ≤ (Real.exp 2 * √x * Real.exp ((σ - 1 / 2) * Real.log x) / t) *
          Real.exp (V * max 0 (Real.log (Real.log x / Real.log T))
            + 3 * V * Real.log (Real.log V) + C * V + 3 * ((σ - 1 / 2) * Real.log x)) :=
        mul_le_mul hdiv (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (div_nonneg hA ht0.le)
    _ = Real.exp 2 * √x / t *
        Real.exp (V * max 0 (Real.log (Real.log x / Real.log T)) + 3 * V * Real.log (Real.log V)
          + C * V + 4 * ((σ - 1 / 2) * Real.log x)) := by
        have key : Real.exp (V * max 0 (Real.log (Real.log x / Real.log T))
            + 3 * V * Real.log (Real.log V) + C * V + 4 * ((σ - 1 / 2) * Real.log x))
          = Real.exp ((σ - 1 / 2) * Real.log x) * Real.exp (V * max 0 (Real.log (Real.log x / Real.log T))
            + 3 * V * Real.log (Real.log V) + C * V + 3 * ((σ - 1 / 2) * Real.log x)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [key]
        ring

end MertensSound.FS
