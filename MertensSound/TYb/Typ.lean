/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import MertensSound.TYb.Deriv
import MertensSound.TYb.Large

/-!
# TYb: the Fejér sums at a typical point, and the resulting bound for `F(1/2+u+it)`
-/

namespace MertensSound.TYb

open Complex ZetaMoments

/-- The body of `FejerBound` for a given constant. -/
def FejerHyp (CF : ℝ) : Prop :=
  ∀ y c : ℝ, 2 ≤ y → 1 ≤ |c| → y ≤ c ^ 2 →
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * fejer (Real.log y * ((ρ : ℂ).im - c))) ∧
    ∑' ρ : XiZero, (xiMult ρ : ℝ) * fejer (Real.log y * ((ρ : ℂ).im - c))
      ≤ (Real.log |c| + CF + 2 * ‖Dpoly y c‖) / Real.log y

lemma Good.basics {CF CT T V : ℝ} (hG : Good CF CT T V) :
    0 < T ∧ 2 ≤ V ∧ 0 < Real.log T ∧ Real.pi ≤ Real.log T / V ∧ 2 ≤ Real.log V := by
  have hπ := Real.pi_gt_three
  have hV3 : 3 ≤ V := by linarith [hG.V2, Real.add_one_le_exp 2]
  have hV0 : 0 < V := by linarith
  have hl : 0 < Real.log T := by nlinarith [hG.piV]
  refine ⟨by linarith [hG.T1], by linarith, hl, ?_, ?_⟩
  · rw [le_div_iff₀ hV0]; exact hG.piV
  · exact (Real.le_log_iff_exp_le hV0).2 hG.V2

lemma xlen_bounds {CF CT T V : ℝ} (hG : Good CF CT T V) : 2 ≤ xlen T V ∧ xlen T V ≤ T := by
  obtain ⟨hT0, hV2, hl, hL, -⟩ := hG.basics
  have hπ := Real.pi_gt_three
  constructor
  · unfold xlen; linarith [Real.add_one_le_exp (Real.log T / V)]
  · unfold xlen
    calc Real.exp (Real.log T / V) ≤ Real.exp (Real.log T) :=
          Real.exp_le_exp.2 (div_le_self hl.le (by linarith))
      _ = T := Real.exp_log hT0

lemma ylen_bounds {CF CT T V : ℝ} (hG : Good CF CT T V) : 2 ≤ ylen T V ∧ ylen T V ≤ T := by
  obtain ⟨hT0, hV2, hl, hL, hlV⟩ := hG.basics
  have hπ := Real.pi_gt_three
  have hV0 : 0 < V := by linarith
  have hlV0 : 0 < Real.log V := by linarith
  have hη0 : 0 < 1 / Real.log V := by positivity
  have hη1 : 1 / Real.log V ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlV
  have hLV : Real.log T / V * V = Real.log T := div_mul_cancel₀ _ hV0.ne'
  have hL0 : 0 ≤ Real.log T / V := by linarith
  have e1 := mul_le_mul_of_nonneg_right hη1 hL0
  have e2 := mul_le_mul_of_nonneg_left hV2 hL0
  have e3 : 0 ≤ 1 / Real.log V * (Real.log T / V) := mul_nonneg hη0.le hL0
  have e4 : (1 + 1 / Real.log V) * (Real.log T / V)
      = Real.log T / V + 1 / Real.log V * (Real.log T / V) := by ring
  constructor
  · unfold ylen
    have := Real.add_one_le_exp ((1 + 1 / Real.log V) * (Real.log T / V))
    linarith
  · unfold ylen
    have h : (1 + 1 / Real.log V) * (Real.log T / V) ≤ Real.log T := by linarith
    calc Real.exp ((1 + 1 / Real.log V) * (Real.log T / V)) ≤ Real.exp (Real.log T) :=
          Real.exp_le_exp.2 h
      _ = T := Real.exp_log hT0

/-- Fejér sum of length `x_V` at a centre `c ∈ [t, t+1]` (uses `Typical.shell`). -/
lemma shell_sum {CF CT T V t c : ℝ} (hF : FejerHyp CF) (hG : Good CF CT T V) (hTt : T ≤ t)
    (ht2 : t ≤ 2 * T) (hty : Typical T V t) (hc1 : t ≤ c) (hc2 : c ≤ t + 1) :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * fejer (Real.log T / V * ((ρ : ℂ).im - c))) ∧
    ∑' ρ : XiZero, (xiMult ρ : ℝ) * fejer (Real.log T / V * ((ρ : ℂ).im - c))
      ≤ 241 / 200 * V := by
  obtain ⟨hT0, hV2, hl, hL, -⟩ := hG.basics
  obtain ⟨hx2, hxT⟩ := xlen_bounds hG
  have hπ := Real.pi_gt_three
  have hV0 : 0 < V := by linarith
  have hT1 := hG.T1
  have hc : 1 ≤ c := by linarith
  have habs : |c| = c := abs_of_pos (by linarith)
  have hcc : c ≤ c ^ 2 := by nlinarith
  obtain ⟨hs, hb⟩ := hF (xlen T V) c hx2 (by rw [habs]; exact hc) (by linarith)
  have hlx : Real.log (xlen T V) = Real.log T / V := by unfold xlen; exact Real.log_exp _
  rw [hlx] at hs hb
  rw [habs] at hb
  refine ⟨hs, hb.trans ?_⟩
  have hD := hty.shell c (by rw [abs_le]; constructor <;> linarith)
  have hlogc : Real.log c ≤ Real.log 3 + Real.log T := by
    rw [← Real.log_mul (by norm_num) hT0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hLpos : 0 < Real.log T / V := by linarith
  rw [div_le_iff₀ hLpos]
  have e : 241 / 200 * V * (Real.log T / V) = 241 / 200 * Real.log T := by fsr
  rw [e]
  linarith [hG.c3]

/-- Fejér sum of length `y_V` at the centre `t` (uses `Typical.core`). -/
lemma core_sum {CF CT T V t : ℝ} (hF : FejerHyp CF) (hG : Good CF CT T V) (hTt : T ≤ t)
    (ht2 : t ≤ 2 * T) (hty : Typical T V t) :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) *
        fejer ((1 + 1 / Real.log V) * (Real.log T / V) * ((ρ : ℂ).im - t))) ∧
    ∑' ρ : XiZero, (xiMult ρ : ℝ) *
        fejer ((1 + 1 / Real.log V) * (Real.log T / V) * ((ρ : ℂ).im - t))
      ≤ V * (1 + 1 / Real.log V / 2) / (1 + 1 / Real.log V) := by
  obtain ⟨hT0, hV2, hl, hL, hlV⟩ := hG.basics
  obtain ⟨hy2, hyT⟩ := ylen_bounds hG
  have hπ := Real.pi_gt_three
  have hV0 : 0 < V := by linarith
  have hlV0 : 0 < Real.log V := by linarith
  have hT1 := hG.T1
  have ht1 : 1 ≤ t := by linarith
  have habs : |t| = t := abs_of_pos (by linarith)
  have htt : t ≤ t ^ 2 := by nlinarith
  obtain ⟨hs, hb⟩ := hF (ylen T V) t hy2 (by rw [habs]; exact ht1) (by linarith)
  have hly : Real.log (ylen T V) = (1 + 1 / Real.log V) * (Real.log T / V) := by
    unfold ylen; exact Real.log_exp _
  rw [hly] at hs hb
  rw [habs] at hb
  refine ⟨hs, hb.trans ?_⟩
  have hD := hty.core
  have hlogt : Real.log t ≤ Real.log 2 + Real.log T := by
    rw [← Real.log_mul (by norm_num) hT0.ne']
    exact Real.log_le_log (by linarith) ht2
  have hc4 := hG.c4
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / Real.log V := ⟨_, rfl⟩
  have hηV : η * Real.log V = 1 := by rw [hη]; exact one_div_mul_cancel hlV0.ne'
  have hη0 : 0 < η := by rw [hη]; positivity
  have hDη : Real.log T / (8 * Real.log V) = Real.log T * η / 8 := by rw [hη]; ring
  rw [hDη] at hD
  have h4 : Real.log 2 + CF ≤ Real.log T * η / 4 := by
    have h := mul_le_mul_of_nonneg_right hc4 (by positivity : (0 : ℝ) ≤ η / 4)
    have e : 4 * (Real.log 2 + CF) * Real.log V * (η / 4)
        = (Real.log 2 + CF) * (η * Real.log V) := by ring
    rw [e, hηV, mul_one] at h
    linarith
  rw [← hη]
  have hLpos : 0 < Real.log T / V := by linarith
  have hnum : Real.log t + CF + 2 * ‖Dpoly (ylen T V) t‖ ≤ Real.log T * (1 + η / 2) := by
    linarith
  calc (Real.log t + CF + 2 * ‖Dpoly (ylen T V) t‖) / ((1 + η) * (Real.log T / V))
      ≤ Real.log T * (1 + η / 2) / ((1 + η) * (Real.log T / V)) := by gcongr
    _ = V * (1 + η / 2) / (1 + η) := by fsr

/-- At a typical point: `F(1/2+u+it) ≤ V/u + c₂ u/(u²+r²) + c₃ u` for every `u > 0`. -/
lemma zeroSum_typical (hRH : RiemannHypothesis) {CF CT T V t u : ℝ} (hF : FejerHyp CF)
    (hG : Good CF CT T V) (hTt : T ≤ t) (ht2 : t ≤ 2 * T) (hty : Typical T V t) (hu : 0 < u) :
    zeroSumRe (zpt t u) ≤ V / u
      + Real.pi ^ 2 / 4 * (241 / 200 * V)
          * (u / (u ^ 2 + (1 / Real.log V / (Real.log T / V)) ^ 2))
      + 241 / 100 * Real.pi ^ 2 * (Real.log T / V) ^ 2 * V * u := by
  obtain ⟨hT0, hV2, hl, hL, hlV⟩ := hG.basics
  have hπ := Real.pi_gt_three
  have hV0 : 0 < V := by linarith
  have hlV0 : 0 < Real.log V := by linarith
  have hLpos : 0 < Real.log T / V := by linarith
  have hη0 : 0 < 1 / Real.log V := by positivity
  have hη1 : 1 / Real.log V ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlV
  have hpiL : Real.pi / (Real.log T / V) ≤ 1 := (div_le_one hLpos).2 hL
  have hpiL0 : 0 ≤ Real.pi / (Real.log T / V) := by positivity
  have h1 := core_sum hF hG hTt ht2 hty
  have h2 := shell_sum hF hG hTt ht2 hty (c := t) le_rfl (by linarith)
  have h3 := shell_sum hF hG hTt ht2 hty (c := t + Real.pi / (Real.log T / V)) (by linarith)
    (by linarith)
  have h := zeroSumRe_le hRH hLpos hη0 hη1 hu h1 h2 h3
  refine h.trans (le_of_eq ?_)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / Real.log V := ⟨_, rfl⟩
  rw [← hη] at hη0 ⊢
  have e1 : (1 + η) / ((1 + η / 2) * u) * (V * (1 + η / 2) / (1 + η)) = V / u := by fsr
  rw [e1]
  ring

end MertensSound.TYb
