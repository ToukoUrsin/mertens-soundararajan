/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import MertensSound.TYb.Typ

/-!
# TYb: Step A (`log|ζ(σ₀+it)| ≥ -60V - C`) and the assembly of `TypicalLower`
-/

namespace MertensSound.TYb

open Complex ZetaMoments

/-- The body of `LowerLemma` for a given constant. -/
def LowerHyp (CL : ℝ) : Prop :=
  ∀ x σ t : ℝ, 2 ≤ x → 1 / 2 < σ → σ ≤ 2 → 1 ≤ |t| → x ≤ t ^ 2 →
    (soundPoly x ((σ : ℂ) + (t : ℂ) * I)).re
        - (1 + x ^ (1 / 2 - σ) / ((σ - 1 / 2) * Real.log x))
            * zeroSumRe ((σ : ℂ) + (t : ℂ) * I) / Real.log x - CL
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖

/-- The body of `TwoSided` for `σmax = 3/2` and a given constant. -/
def TwoSidedHyp (CT : ℝ) : Prop :=
  ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ abs s.im → riemannZeta s ≠ 0 →
    abs ((logDeriv riemannZeta s).re - zeroSumRe s + 1 / 2 * Real.log (abs s.im)) ≤ CT

lemma pi_sq_le : Real.pi ^ 2 ≤ 993 / 100 := by
  have h1 := Real.pi_gt_three
  have h2 : Real.pi < 315 / 100 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have h3 := mul_pos (sub_pos.2 h2) (by linarith : 0 < 315 / 100 + Real.pi)
  nlinarith

lemma algA {l V lv pi F : ℝ} (hl : 0 < l) (hV : 0 < V) (hlv : 0 < lv)
    (hpi : pi ^ 2 ≤ 993 / 100)
    (hF : F ≤ V / (V / l)
      + pi ^ 2 / 4 * (241 / 200 * V) * ((V / l) / ((V / l) ^ 2 + (1 / lv / (l / V)) ^ 2))
      + 241 / 100 * pi ^ 2 * (l / V) ^ 2 * V * (V / l)) :
    F ≤ 28 * l := by
  have f1 : V / (V / l) = l := by fsr
  have f3 : 241 / 100 * pi ^ 2 * (l / V) ^ 2 * V * (V / l) = 241 / 100 * pi ^ 2 * l := by fsr
  have f2 : (V / l) / ((V / l) ^ 2 + (1 / lv / (l / V)) ^ 2) ≤ l / V := by
    rw [div_le_iff₀ (by positivity)]
    have e : l / V * ((V / l) ^ 2 + (1 / lv / (l / V)) ^ 2)
        = V / l + l / V * (1 / lv / (l / V)) ^ 2 := by fsr
    rw [e]
    have : 0 ≤ l / V * (1 / lv / (l / V)) ^ 2 := by positivity
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi hV.le
  have hp' := mul_le_mul_of_nonneg_right hpi hl.le
  have f2' : pi ^ 2 / 4 * (241 / 200 * V)
      * ((V / l) / ((V / l) ^ 2 + (1 / lv / (l / V)) ^ 2)) ≤ 3 * V * (l / V) :=
    mul_le_mul (by linarith) f2 (by positivity) (by positivity)
  have f4 : 3 * V * (l / V) = 3 * l := by fsr
  rw [f1, f3] at hF
  linarith

lemma algB1 {l V lv : ℝ} (hl : 0 < l) (hV : 0 < V) (hlv : 0 < lv) :
    ((V / l) ^ 2 + (1 / lv / (l / V)) ^ 2) / (1 / lv / (l / V)) ^ 2 = 1 + lv ^ 2 := by
  fsr

lemma algB2 {l V pi : ℝ} (hl : 0 < l) (hV : 0 < V) :
    241 / 100 * pi ^ 2 * (l / V) ^ 2 * V * (V / l) ^ 2 / 2 = 241 / 200 * pi ^ 2 * V := by
  fsr

/-- Step A: at `σ₀ = 1/2 + V/log T`. -/
lemma stepA (hRH : RiemannHypothesis) {CF CT CL T V t : ℝ} (hF : FejerHyp CF)
    (hLL : LowerHyp CL) (hG : Good CF CT T V) (hTt : T ≤ t) (ht2 : t ≤ 2 * T)
    (hty : Typical T V t) :
    -(60 * V) - CL ≤ lz t (V / Real.log T) := by
  obtain ⟨hT0, hV2, hl, hL, hlV⟩ := hG.basics
  obtain ⟨hx2, hxT⟩ := xlen_bounds hG
  have hπ := Real.pi_gt_three
  have hV0 : 0 < V := by linarith
  have hlV0 : 0 < Real.log V := by linarith
  have hT1 := hG.T1
  have ht1 : 1 ≤ t := by linarith
  have habs : |t| = t := abs_of_pos (by linarith)
  have htt : t ≤ t ^ 2 := by nlinarith
  have ha0 : 0 < V / Real.log T := by positivity
  have ha1 : V / Real.log T ≤ 1 := by
    rw [div_le_one hl]
    nlinarith [hG.piV]
  have h := hLL (xlen T V) (1 / 2 + V / Real.log T) t hx2 (by linarith) (by linarith)
    (by rw [habs]; exact ht1) (by linarith)
  have hlx : Real.log (xlen T V) = Real.log T / V := by unfold xlen; exact Real.log_exp _
  have hden : (1 / 2 + V / Real.log T - 1 / 2) * (Real.log T / V) = 1 := by fsr
  rw [hlx, hden, div_one] at h
  have h' : (soundPoly (xlen T V) (zpt t (V / Real.log T))).re
      - (1 + xlen T V ^ (1 / 2 - (1 / 2 + V / Real.log T)))
          * zeroSumRe (zpt t (V / Real.log T)) / (Real.log T / V) - CL
      ≤ lz t (V / Real.log T) := h
  have hre : -(2 * V) ≤ (soundPoly (xlen T V) (zpt t (V / Real.log T))).re := by
    have h1 := Complex.abs_re_le_norm (soundPoly (xlen T V) (zpt t (V / Real.log T)))
    have h2 := neg_abs_le (soundPoly (xlen T V) (zpt t (V / Real.log T))).re
    have h3 : ‖soundPoly (xlen T V) (zpt t (V / Real.log T))‖ ≤ 2 * V := hty.poly
    linarith
  have hFz := zeroSum_typical hRH hF hG hTt ht2 hty ha0
  have hF0 : 0 ≤ zeroSumRe (zpt t (V / Real.log T)) :=
    zeroSumRe_nonneg hRH (by rw [zpt_re]; linarith)
  have hF28 := algA hl hV0 hlV0 pi_sq_le hFz
  have hx1 : (1 : ℝ) ≤ xlen T V := by linarith
  have hpw : xlen T V ^ (1 / 2 - (1 / 2 + V / Real.log T)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hpw0 : 0 ≤ xlen T V ^ (1 / 2 - (1 / 2 + V / Real.log T)) :=
    Real.rpow_nonneg (by linarith) _
  have hLpos : 0 < Real.log T / V := by linarith
  have hcoef : (1 + xlen T V ^ (1 / 2 - (1 / 2 + V / Real.log T)))
      * zeroSumRe (zpt t (V / Real.log T)) / (Real.log T / V) ≤ 56 * V := by
    have h1 : (1 + xlen T V ^ (1 / 2 - (1 / 2 + V / Real.log T)))
        * zeroSumRe (zpt t (V / Real.log T)) ≤ 2 * (28 * Real.log T) :=
      mul_le_mul (by linarith) hF28 hF0 (by norm_num)
    calc (1 + xlen T V ^ (1 / 2 - (1 / 2 + V / Real.log T)))
          * zeroSumRe (zpt t (V / Real.log T)) / (Real.log T / V)
        ≤ 2 * (28 * Real.log T) / (Real.log T / V) := by gcongr
      _ = 56 * V := by fsr
  linarith

/-- `TypicalLower` for given constants and "good" `(T, V)`. -/
theorem typicalLower_aux (hRH : RiemannHypothesis) {CF CT CL T V t a : ℝ} (hF : FejerHyp CF)
    (hT : TwoSidedHyp CT) (hLL : LowerHyp CL) (hG : Good CF CT T V) (hTt : T ≤ t)
    (ht2 : t ≤ 2 * T) (hty : Typical T V t) (ha : 0 < a) (ha1 : a ≤ 1) :
    -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V)
        - (80 + |CL|) * V - a * Real.log T ≤ lz t a := by
  obtain ⟨hT0, hV2, hl, hL, hlV⟩ := hG.basics
  have hπ := Real.pi_gt_three
  have hπsq := pi_sq_le
  have hV0 : 0 < V := by linarith
  have hlV0 : 0 < Real.log V := by linarith
  have hT1 := hG.T1
  have ht0 : t ≠ 0 := (by linarith : (0 : ℝ) < t).ne'
  have ha0 : 0 < V / Real.log T := by positivity
  have ha01 : V / Real.log T ≤ 1 := by
    rw [div_le_one hl]
    nlinarith [hG.piV]
  have hllV : 0 ≤ Real.log (Real.log V) := Real.log_nonneg (by linarith)
  have hA := stepA hRH hF hLL hG hTt ht2 hty
  have hCL : CL ≤ |CL| * V := by
    have h1 := le_abs_self CL
    have h2 := abs_nonneg CL
    nlinarith
  have hmax0 : 0 ≤ max 0 (Real.log (V / (a * Real.log T))) := le_max_left _ _
  have hVmax : 0 ≤ V * max 0 (Real.log (V / (a * Real.log T))) := mul_nonneg hV0.le hmax0
  have hVll : 0 ≤ V * Real.log (Real.log V) := mul_nonneg hV0.le hllV
  have haT : 0 ≤ a * Real.log T := by positivity
  rcases le_or_gt (V / Real.log T) a with hcase | hcase
  · have hup := stepUp hRH (K := Real.log T) ht0 ha0 hcase
      (fun u hu1 hu2 => (re_logDeriv_bounds hRH hT hT1 hG.c5 hTt ht2
        (lt_of_lt_of_le ha0 hu1) (hu2.trans ha1)).2)
    have e : Real.log T * (a - V / Real.log T) = a * Real.log T - V := by fsr
    rw [e] at hup
    linarith
  · have hr : 0 < 1 / Real.log V / (Real.log T / V) := by positivity
    have hB := stepB hRH (a0 := V / Real.log T) (r := 1 / Real.log V / (Real.log T / V))
      (V := V) (c2 := Real.pi ^ 2 / 4 * (241 / 200 * V))
      (c3 := 241 / 100 * Real.pi ^ 2 * (Real.log T / V) ^ 2 * V) ht0 hr ha hcase.le
      (by positivity) (by positivity)
      (fun u hu1 hu2 =>
        ((re_logDeriv_bounds hRH hT hT1 hG.c5 hTt ht2 (lt_of_lt_of_le ha hu1)
          (hu2.trans ha01)).1).trans
          (zeroSum_typical hRH hF hG hTt ht2 hty (lt_of_lt_of_le ha hu1)))
    have e1 : Real.log (V / Real.log T) - Real.log a = Real.log (V / (a * Real.log T)) := by
      rw [← Real.log_div ha0.ne' ha.ne']
      congr 1
      fsr
    have e2 := algB1 hl hV0 hlV0
    have e3 := algB2 (pi := Real.pi) hl hV0
    rw [e1, e2, e3] at hB
    have hp := mul_le_mul_of_nonneg_right hπsq hV0.le
    have hc2 : Real.pi ^ 2 / 4 * (241 / 200 * V) ≤ 3 * V := by linarith
    have h13 : 241 / 200 * Real.pi ^ 2 * V ≤ 13 * V := by linarith
    have hlog0 : 0 ≤ Real.log (1 + Real.log V ^ 2) :=
      Real.log_nonneg (by nlinarith [sq_nonneg (Real.log V)])
    have hlog : 1 / 2 * Real.log (1 + Real.log V ^ 2) ≤ 1 + Real.log (Real.log V) := by
      have h1 : Real.log (1 + Real.log V ^ 2) ≤ Real.log (2 * Real.log V ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      push_cast at h1
      linarith
    have hc2l : Real.pi ^ 2 / 4 * (241 / 200 * V) / 2 * Real.log (1 + Real.log V ^ 2)
        ≤ 3 * V * (1 + Real.log (Real.log V)) := by
      have e : Real.pi ^ 2 / 4 * (241 / 200 * V) / 2 * Real.log (1 + Real.log V ^ 2)
          = Real.pi ^ 2 / 4 * (241 / 200 * V) * (1 / 2 * Real.log (1 + Real.log V ^ 2)) := by
        ring
      rw [e]
      exact mul_le_mul hc2 hlog (by linarith) (by linarith)
    have hmax : Real.log (V / (a * Real.log T)) ≤ max 0 (Real.log (V / (a * Real.log T))) :=
      le_max_right _ _
    have hVm := mul_le_mul_of_nonneg_left hmax hV0.le
    linarith

end MertensSound.TYb
