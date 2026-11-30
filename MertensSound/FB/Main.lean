/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import ZetaMoments.ZeroBasics
import ZetaMoments.PFb.Main
import ZetaMoments.DDa.Main
import ZetaMoments.OSb.Main
import ZetaMoments.EFa.Main
import MertensSound.FB.NonZero

/-!
# FB: FejerBound (milestone FB), all points of the critical line, by continuity
-/

namespace MertensSound.FB

open Complex ZetaMoments Filter Topology

theorem continuous_Dpoly (y : ℝ) : Continuous (fun c : ℝ => Dpoly y c) := by
  unfold Dpoly
  refine continuous_finsetSum _ fun n hn => ?_
  refine (continuous_const.mul ?_).mul continuous_const
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)

/-- Near any point of the critical line (the point itself excluded) zeta does not vanish. -/
theorem eventually_zeta_ne (c : ℝ) : ∀ᶠ c' in 𝓝[≠] c, riemannZeta (sc c') ≠ 0 := by
  have hG : ((fun ρ : XiZero => (ρ : ℂ).im) '' {ρ : XiZero | ‖(ρ : ℂ)‖ ≤ |c| + 2}).Finite :=
    (xiZero_finite_norm_le (|c| + 2)).image _
  have hcl : IsClosed
      (((fun ρ : XiZero => (ρ : ℂ).im) '' {ρ : XiZero | ‖(ρ : ℂ)‖ ≤ |c| + 2}) \ {c}) :=
    (hG.subset Set.sdiff_subset).isClosed
  have h1 : (((fun ρ : XiZero => (ρ : ℂ).im) '' {ρ : XiZero | ‖(ρ : ℂ)‖ ≤ |c| + 2}) \ {c})ᶜ
      ∈ 𝓝 c := hcl.isOpen_compl.mem_nhds (by simp)
  have h2 : Metric.ball c 1 ∈ 𝓝 c := Metric.ball_mem_nhds c one_pos
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1, h2] with c' hc1 hc2 hne hz
  rw [Metric.mem_ball, Real.dist_eq] at hc2
  have hnorm : ‖sc c'‖ ≤ |c| + 2 := by
    have h3 := Complex.norm_le_abs_re_add_abs_im (sc c')
    rw [sc_re, sc_im] at h3
    have h4 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    have h5 := abs_sub_abs_le_abs_sub c' c
    linarith
  have hxi : Complex.riemannXi (sc c') = 0 :=
    riemannXi_eq_zero_of_riemannZeta_eq_zero (by rw [sc_re]; norm_num) (sc_ne_one c') hz
  exact hc1 ⟨⟨⟨sc c', hxi⟩, hnorm, sc_im c'⟩, hne⟩

/-- (FB) Fejér-kernel zero count from the explicit formula on the critical line, under RH. -/
theorem fejerBound (hRH : RiemannHypothesis) : MertensSound.FejerBound := by
  obtain ⟨C, hC⟩ := fejerBound_of_ne_zero hRH
  refine ⟨C, fun y c hy hc hyc => ?_⟩
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hsum := summable_fejer hRH hL c
  refine ⟨hsum, ?_⟩
  refine hsum.tsum_le_of_sum_le fun F => ?_
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, abs_zero] at hc
    linarith
  -- approach c from the side away from 0
  obtain ⟨l, hl, hlne, hlc⟩ : ∃ l : Filter ℝ, l ≤ 𝓝[≠] c ∧ l.NeBot ∧ ∀ᶠ c' in l, |c| ≤ |c'| := by
    rcases le_or_gt 0 c with h | h
    · refine ⟨𝓝[>] c, nhdsWithin_mono c (fun x hx =>
        Set.mem_compl_singleton_iff.2 (show c < x from hx).ne'), inferInstance, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with c' hc'
      have hc'' : c < c' := hc'
      rw [abs_of_nonneg h, abs_of_nonneg (h.trans hc''.le)]
      exact hc''.le
    · refine ⟨𝓝[<] c, nhdsWithin_mono c (fun x hx =>
        Set.mem_compl_singleton_iff.2 (show x < c from hx).ne), inferInstance, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with c' hc'
      have hc'' : c' < c := hc'
      rw [abs_of_neg h, abs_of_neg (hc''.trans h)]
      linarith
  have := hlne
  have hl' : l ≤ 𝓝 c := hl.trans nhdsWithin_le_nhds
  have hev : ∀ᶠ c' in l,
      ∑ ρ ∈ F, (xiMult ρ : ℝ) * fejer (Real.log y * ((ρ : ℂ).im - c'))
        ≤ (Real.log |c'| + C + 2 * ‖Dpoly y c'‖) / Real.log y := by
    filter_upwards [(eventually_zeta_ne c).filter_mono hl, hlc] with c' hz hcc
    have h1 : 1 ≤ |c'| := hc.trans hcc
    have h3 : |c| ^ 2 ≤ |c'| ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hcc 2
    rw [sq_abs, sq_abs] at h3
    have h2 : y ≤ c' ^ 2 := hyc.trans h3
    exact ((summable_fejer hRH hL c').sum_le_tsum F
      (fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (fejer_nonneg _))).trans (hC y c' hy h1 h2 hz)
  have hcontL : Continuous (fun c' : ℝ =>
      ∑ ρ ∈ F, (xiMult ρ : ℝ) * fejer (Real.log y * ((ρ : ℂ).im - c'))) :=
    continuous_finsetSum F fun ρ _ => continuous_const.mul
      (continuous_fejer.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hcontR : ContinuousAt (fun c' : ℝ =>
      (Real.log |c'| + C + 2 * ‖Dpoly y c'‖) / Real.log y) c :=
    (((continuous_abs.continuousAt.log (abs_ne_zero.2 hc0)).add continuousAt_const).add
      (continuousAt_const.mul (continuous_Dpoly y).norm.continuousAt)).div_const _
  exact le_of_tendsto_of_tendsto ((hcontL.tendsto c).mono_left hl') (hcontR.tendsto.mono_left hl')
    hev

end MertensSound.FB

#print axioms MertensSound.FB.fejerBound
