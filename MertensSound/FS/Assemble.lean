/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.FS.Core

/-!
# FS: the bound for one large x (block sums + final absorption)
-/

namespace MertensSound.FS

open Real Complex

/-- The sum of the typical vertical bounds over all n in [2^j0, 2^J). -/
theorem sb_bound {Ca B T0a C C₂ x : ℝ} {j0 J : ℕ}
    (hAT : ∀ T V : ℝ, T0a ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 →
      ∀ S : Finset ℕ,
        (∀ n ∈ S, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧
          ∃ t : ℝ, (n : ℝ) ≤ t ∧ t ≤ n + 1 ∧ ¬ Typical T V t) →
        (S.card : ℝ) ≤ T * Real.log T ^ B *
          Real.exp (-(V * Real.log (V / Real.log (Real.log T)))
            + 2 * V * Real.log (Real.log V) + Ca * V))
    (hBO : ∀ T V : ℝ, Real.exp (√(Real.log x)) ≤ T → T ≤ 2 * x ^ 2 →
      Real.log (Real.log T) ^ 2 ≤ V → V ≤ Real.log T / Real.log (Real.log T) + 1 →
      Real.log T ^ B *
        Real.exp (-(V * Real.log (V / Real.log (Real.log T)))
          + 2 * V * Real.log (Real.log V) + Ca * V) *
        Real.exp ((V + 1) * max 0 (Real.log (Real.log x / Real.log T))
          + 3 * (V + 1) * Real.log (Real.log (V + 1)) + C₂ * (V + 1))
      ≤ Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13))
    (hl : 16 ≤ Real.log x) (hL2 : 2 ≤ Real.log (Real.log x))
    (hLC : C₂ ≤ Real.log (Real.log x))
    (hj0 : Real.exp (√(Real.log x)) ≤ (2 : ℝ) ^ j0) (hJ' : (2 : ℝ) ^ J ≤ 2 * x ^ 2)
    (hgood : ∀ T : ℝ, Real.exp (√(Real.log x)) ≤ T → T ≤ x ^ 2 →
      TOK C T ∧ T0a ≤ T ∧ ∀ m : ℕ, AllTyp T (Vhi T) m) :
    ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Efun C₂ x (Tn m) (level (Tn m) m) / Tn m
      ≤ (J : ℝ) * (3 * Real.log x * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13)) := by
  have hl0 : 0 < Real.log x := by linarith
  refine blocks_sum (mul_nonneg (mul_nonneg (by norm_num) hl0.le) (Real.exp_pos _).le) ?_
  intro j hj1 hj2 S hS hcard
  have hT1 : Real.exp (√(Real.log x)) ≤ (2 : ℝ) ^ j :=
    le_trans hj0 (pow_le_pow_right₀ (by norm_num) hj1)
  have hT2 : (2 : ℝ) ^ j ≤ x ^ 2 := by
    have h : (2 : ℝ) * 2 ^ j ≤ 2 ^ J := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hj2
    linarith
  obtain ⟨tok, hT0, hall⟩ := hgood _ hT1 hT2
  obtain ⟨hlT1, hlT2⟩ := logT_bounds hT1 hT2
  have hlo := Efun_lo (C₂ := C₂) (by linarith) hL2 hLC hlT1 hlT2 tok.mu
  have hb := block_sum (C₂ := C₂) (x := x) hAT
    (fun V h1 h2 => hBO _ V hT1 (by linarith [sq_nonneg x]) h1 h2) hlo hT0 (by positivity)
    tok.div_nonneg tok.lohi S (fun m hm => ⟨(hS m hm).1, (hS m hm).2, hall m⟩) hcard
  refine le_trans hb ?_
  have hV : (Vhi ((2 : ℝ) ^ j) : ℝ) + 1 ≤ 3 * Real.log x := by
    have h3 := Nat.ceil_lt_add_one tok.div_nonneg
    have h4 := tok.div_le
    unfold Vhi
    linarith
  calc ((Vhi ((2 : ℝ) ^ j) : ℝ) + 1) * ((2 : ℝ) ^ j * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13))
      ≤ (3 * Real.log x) * ((2 : ℝ) ^ j * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13)) :=
        mul_le_mul_of_nonneg_right hV (by positivity)
    _ = 3 * Real.log x * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13) * (2 : ℝ) ^ j := by ring

/-- The final arithmetic. -/
theorem absorb_arith {M I p Cp s l2 X N0 K S e2 e3 e4 : ℝ}
    (hP : |M - p * I| ≤ Cp * s * l2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hI : |I| ≤ (N0 * (2 * e3 * s * K) + e2 * s * S)
      + (e2 * s * N0 * K + e3 * s * (2 * S)) + 2 * e4)
    (hA : N0 * K ≤ 2 * X) (hS : S ≤ 12 * X) (hX : 1 ≤ X) (hs : 1 ≤ s)
    (hl2 : l2 ≤ X) (hl20 : 0 ≤ l2) (h2 : 0 ≤ e2) (h3 : 0 ≤ e3) (h4 : 0 ≤ e4) :
    |M| ≤ (|Cp| + 28 * e3 + 14 * e2 + 2 * e4) * s * X := by
  have hs0 : 0 ≤ s := by linarith
  have a1 : e3 * s * (N0 * K) ≤ e3 * s * (2 * X) :=
    mul_le_mul_of_nonneg_left hA (mul_nonneg h3 hs0)
  have a2 : e2 * s * S ≤ e2 * s * (12 * X) := mul_le_mul_of_nonneg_left hS (mul_nonneg h2 hs0)
  have a3 : e2 * s * (N0 * K) ≤ e2 * s * (2 * X) :=
    mul_le_mul_of_nonneg_left hA (mul_nonneg h2 hs0)
  have a4 : e3 * s * S ≤ e3 * s * (12 * X) := mul_le_mul_of_nonneg_left hS (mul_nonneg h3 hs0)
  have a5 : (1 : ℝ) ≤ s * X := by nlinarith
  have a6 : e4 * 1 ≤ e4 * (s * X) := mul_le_mul_of_nonneg_left a5 h4
  have a7 : Cp * s * l2 ≤ |Cp| * s * X :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self Cp) hs0) hl2 hl20
      (mul_nonneg (abs_nonneg _) hs0)
  have hpI : |p * I| ≤ |I| := by
    rw [abs_mul, abs_of_nonneg hp0]
    calc p * |I| ≤ 1 * |I| := mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
      _ = |I| := one_mul _
  have hI' := le_trans hpI hI
  rw [abs_le] at hP hI' ⊢
  constructor <;> linarith

/-- The bound for one x, all constants and thresholds being given. -/
theorem final_x {Cb C T₀ Ca B T0a Cp x : ℝ}
    (hRH : RiemannHypothesis) (hKB : KernelBound) (hCb : 0 ≤ Cb)
    (hLB : ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
      -(Cb * Real.log (|t| + 3) * Real.log (3 / (σ - 1 / 2)))
        ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖)
    (hC : 0 ≤ C)
    (hTY : ∀ T V t a : ℝ, T₀ ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 → T ≤ t → t ≤ 2 * T → Typical T V t →
      0 < a → a ≤ 1 →
      -(V * max 0 (Real.log (V / (a * Real.log T)))) - 3 * V * Real.log (Real.log V) - C * V
          - a * Real.log T
        ≤ Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I)‖)
    (hAT : ∀ T V : ℝ, T0a ≤ T → Real.log (Real.log T) ^ 2 ≤ V →
      V ≤ Real.log T / Real.log (Real.log T) + 1 →
      ∀ S : Finset ℕ,
        (∀ n ∈ S, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧
          ∃ t : ℝ, (n : ℝ) ≤ t ∧ t ≤ n + 1 ∧ ¬ Typical T V t) →
        (S.card : ℝ) ≤ T * Real.log T ^ B *
          Real.exp (-(V * Real.log (V / Real.log (Real.log T)))
            + 2 * V * Real.log (Real.log V) + Ca * V))
    (hBO : ∀ T V : ℝ, Real.exp (√(Real.log x)) ≤ T → T ≤ 2 * x ^ 2 →
      Real.log (Real.log T) ^ 2 ≤ V → V ≤ Real.log T / Real.log (Real.log T) + 1 →
      Real.log T ^ B *
        Real.exp (-(V * Real.log (V / Real.log (Real.log T)))
          + 2 * V * Real.log (Real.log V) + Ca * V) *
        Real.exp ((V + 1) * max 0 (Real.log (Real.log x / Real.log T))
          + 3 * (V + 1) * Real.log (Real.log (V + 1)) + (C + 4) * (V + 1))
      ≤ Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13))
    (hPE : ∀ N : ℕ, x ≤ (N : ℝ) →
      |mertens x - 1 / Real.pi *
          (∫ t in (0 : ℝ)..(N : ℝ), Gker x (hlen x) ((cline x : ℂ) + (t : ℂ) * I)).re|
        ≤ Cp * Real.sqrt x * Real.log x ^ 2)
    (hCD : ContourBound)
    (hx3 : 3 ≤ x) (hl : 16 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
    (hL2 : 2 ≤ Real.log (Real.log x)) (hLC : C + 4 ≤ Real.log (Real.log x))
    (hLb : 2 + 6 * Cb ≤ Real.log (Real.log x))
    (hG : ∀ T : ℝ, Real.exp (√(Real.log x)) ≤ T →
      TOK C T ∧ T₀ ≤ T ∧ T0a ≤ T ∧ ∀ m : ℕ, AllTyp T (Vhi T) m) :
    |mertens x| ≤ (|Cp| + 28 * Real.exp 3 + 14 * Real.exp 2 + 2 * Real.exp 4) * √x
      * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 14) := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hL0 : 0 ≤ Real.log (Real.log x) := by linarith
  obtain ⟨j0, hj0, hj0'⟩ := exists_pow_two (Real.sqrt_nonneg (Real.log x))
  obtain ⟨J, hJa, hJb⟩ := exists_pow_two (y := 2 * Real.log x) (by linarith)
  have hexp : Real.exp (2 * Real.log x) = x ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hx0]; ring
  rw [hexp] at hJa hJb
  have hs : √(Real.log x) ≤ Real.log x := by
    have h1 : √(Real.log x) ≤ √(Real.log x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hl0.le] at h1
  have he : Real.exp (√(Real.log x)) ≤ x := by
    calc Real.exp (√(Real.log x)) ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hs
      _ = x := Real.exp_log hx0
  have hxx : 3 * x ≤ x ^ 2 := by nlinarith
  have hltR : (2 : ℝ) ^ j0 < (2 : ℝ) ^ J := by linarith
  have hlt : 2 ^ j0 < 2 ^ J := by exact_mod_cast hltR
  have hgoodC : ∀ T : ℝ, Real.exp (√(Real.log x)) ≤ T → T ≤ x ^ 2 →
      TOK C T ∧ T₀ ≤ T ∧ ∀ m : ℕ, AllTyp T (Vhi T) m := fun T h1 _ =>
    ⟨(hG T h1).1, (hG T h1).2.1, (hG T h1).2.2.2⟩
  have hgoodA : ∀ T : ℝ, Real.exp (√(Real.log x)) ≤ T → T ≤ x ^ 2 →
      TOK C T ∧ T0a ≤ T ∧ ∀ m : ℕ, AllTyp T (Vhi T) m := fun T h1 _ =>
    ⟨(hG T h1).1, (hG T h1).2.2.1, (hG T h1).2.2.2⟩
  have core := core_bound hRH hKB hCb hLB hC hTY hx1 hl hh hj0 hJa hJb hgoodC hlt hCD
  have hxN : x ≤ ((2 ^ J : ℕ) : ℝ) := by push_cast; linarith
  have hP := hPE (2 ^ J) hxN
  -- sizes
  have hX13 : 1 ≤ Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13) :=
    Real.one_le_exp (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL0 13))
  have hX14 : 1 ≤ Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 14) :=
    Real.one_le_exp (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL0 14))
  have hba := block_absorb (x := x) (by linarith) hL2
  have hl2X : Real.log x ^ 2 ≤ Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 14) :=
    le_trans (le_mul_of_one_le_right (sq_nonneg _) hX13) hba
  have hs1 : (1 : ℝ) ≤ √x := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ x by linarith)
    rwa [Real.sqrt_one] at this
  have hJ4 : (J : ℝ) ≤ 4 * Real.log x := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ J) hJb
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_two_lt_d9
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (sub_nonneg.mpr h2.le)]
  have hSB : ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Bn C x m ≤ 12 * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 14) := by
    have hsb : ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Bn C x m
        ≤ (J : ℝ) * (3 * Real.log x * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13)) :=
      sb_bound (C := C) (C₂ := C + 4) hAT hBO hl hL2 hLC hj0 hJb hgoodA
    calc ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Bn C x m
        ≤ (J : ℝ) * (3 * Real.log x * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13)) := hsb
      _ ≤ (4 * Real.log x) * (3 * Real.log x * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13)) :=
          mul_le_mul_of_nonneg_right hJ4
            (mul_nonneg (mul_nonneg (by norm_num) hl0.le) (Real.exp_pos _).le)
      _ = 12 * (Real.log x ^ 2 * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 13)) := by ring
      _ ≤ 12 * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 14) := by linarith
  have hA : (2 : ℝ) ^ j0 * Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x)) ≤ 2 * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 14) := by
    have hE1 : 1 ≤ Real.exp (√(Real.log x)) := Real.one_le_exp (Real.sqrt_nonneg _)
    have he2 : (5 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hlogN : Real.log ((2 : ℝ) ^ j0 + 3) ≤ √(Real.log x) + 2 := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
      have := mul_le_mul_of_nonneg_left he2 (Real.exp_pos (√(Real.log x))).le
      linarith
    have hlog3 : 0 ≤ Real.log (3 * Real.log x) := Real.log_nonneg (by linarith)
    have hK : Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x)) ≤ Real.exp (Cb * (√(Real.log x) + 2) * Real.log (3 * Real.log x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogN hCb) hlog3)
    have hca := crude_absorb (x := x) hCb (by linarith) hL2 hLb
    calc (2 : ℝ) ^ j0 * Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x))
        ≤ (2 * Real.exp (√(Real.log x))) * Real.exp (Cb * (√(Real.log x) + 2) * Real.log (3 * Real.log x)) :=
          mul_le_mul hj0' hK (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (√(Real.log x) + Cb * (√(Real.log x) + 2) * Real.log (3 * Real.log x)) := by rw [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (√(Real.log x) + 1 + Cb * (√(Real.log x) + 2) * Real.log (3 * Real.log x)) := by
          have := Real.exp_le_exp.mpr (show √(Real.log x) + Cb * (√(Real.log x) + 2) * Real.log (3 * Real.log x)
            ≤ √(Real.log x) + 1 + Cb * (√(Real.log x) + 2) * Real.log (3 * Real.log x) by linarith)
          linarith
      _ ≤ 2 * Real.exp (√(Real.log x) * Real.log (Real.log x) ^ 14) := by linarith
  have hpi1 : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  exact absorb_arith hP (by positivity) hpi1 core hA hSB hX14 hs1 hl2X (sq_nonneg _)
    (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le

end MertensSound.FS
