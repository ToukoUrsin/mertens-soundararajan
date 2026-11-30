/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic
import MertensSound.FS.Pieces
import MertensSound.FS.Block

/-!
# FS: the staircase contour and the three sums of ContourBound
-/

namespace MertensSound.FS

open Real Complex

/-- The staircase abscissae: 1/2 + V_n/log x for N0 ≤ n < N, and 1/2 + 1/log x otherwise. -/
noncomputable def stair (x : ℝ) (N0 N : ℕ) (n : ℕ) : ℝ :=
  if N0 ≤ n ∧ n < N then 1 / 2 + (level (Tn n) n : ℝ) / Real.log x else 1 / 2 + 1 / Real.log x

theorem stair_in {x : ℝ} {N0 N n : ℕ} (h1 : N0 ≤ n) (h2 : n < N) :
    stair x N0 N n = 1 / 2 + (level (Tn n) n : ℝ) / Real.log x := by
  unfold stair; rw [if_pos ⟨h1, h2⟩]

theorem stair_out {x : ℝ} {N0 N n : ℕ} (h : ¬ (N0 ≤ n ∧ n < N)) :
    stair x N0 N n = 1 / 2 + 1 / Real.log x := by
  unfold stair; rw [if_neg h]

/-- The bound for the vertical piece number m, divided by e²√x. -/
noncomputable def Bn (C x : ℝ) (m : ℕ) : ℝ := Efun (C + 4) x (Tn m) (level (Tn m) m) / Tn m

theorem Bn_nonneg (C x : ℝ) (m : ℕ) : 0 ≤ Bn C x m :=
  div_nonneg (Efun_pos _ _ _ _).le (Tn_pos m).le

theorem good_n {C T₀ x : ℝ} {j0 J : ℕ}
    (hj0 : Real.exp (√(Real.log x)) ≤ (2 : ℝ) ^ j0) (hJ' : (2 : ℝ) ^ J ≤ 2 * x ^ 2)
    (hgood : ∀ T : ℝ, Real.exp (√(Real.log x)) ≤ T → T ≤ x ^ 2 →
      TOK C T ∧ T₀ ≤ T ∧ ∀ m : ℕ, AllTyp T (Vhi T) m)
    {n : ℕ} (hn1 : 2 ^ j0 ≤ n) (hn2 : n < 2 ^ J) :
    PairOK C T₀ x (Tn n) (level (Tn n) n) ∧ AllTyp (Tn n) (level (Tn n) n) n ∧
      Tn n ≤ (n : ℝ) ∧ (n : ℝ) + 1 ≤ 2 * Tn n ∧ Tn n ≤ x ^ 2 := by
  have hn0 : 1 ≤ n := le_trans Nat.one_le_two_pow hn1
  have hT1 : Real.exp (√(Real.log x)) ≤ Tn n := by
    refine le_trans hj0 ?_
    rw [← Tn_pow]; exact Tn_mono hn1
  have hT2 : Tn n ≤ x ^ 2 := by
    have hk : Nat.log 2 n < J := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hn2
    have h2 : (2 : ℝ) * Tn n ≤ 2 ^ J := by
      unfold Tn; rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hk
    linarith
  obtain ⟨tok, hT0, hall⟩ := hgood _ hT1 hT2
  have hspec := level_spec ⟨Vhi (Tn n), tok.lohi, hall n⟩
  have hle := level_le tok.lohi (hall n)
  obtain ⟨a1, a2, a3, a4⟩ := tok.level_facts hspec.1 hle
  exact ⟨⟨tok, hT0, Tn_pos n, (logT_bounds hT1 hT2).2, a1, a2, a3, a4⟩, hspec.2, Tn_le hn0,
    succ_le_two_Tn n, hT2⟩

section

variable {Cb C T₀ x : ℝ} {j0 J : ℕ}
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
  (hx : 1 < x) (hl : 16 ≤ Real.log x) (hh : Real.log x ^ 2 ≤ √x)
  (hj0 : Real.exp (√(Real.log x)) ≤ (2 : ℝ) ^ j0)
  (hJ : x ^ 2 ≤ (2 : ℝ) ^ J) (hJ' : (2 : ℝ) ^ J ≤ 2 * x ^ 2)
  (hgood : ∀ T : ℝ, Real.exp (√(Real.log x)) ≤ T → T ≤ x ^ 2 →
      TOK C T ∧ T₀ ≤ T ∧ ∀ m : ℕ, AllTyp T (Vhi T) m)
  (hlt : 2 ^ j0 < 2 ^ J)

include hRH hKB hCb hLB hC hTY hx hl hh hj0 hJ hJ' hgood hlt

theorem vert_sum :
    ∑ n ∈ Finset.range (2 ^ J), ∫ t in (n : ℝ)..(n : ℝ) + 1,
        ‖Gker x (hlen x) ((stair x (2 ^ j0) (2 ^ J) n : ℂ) + (t : ℂ) * I)‖
      ≤ (2 : ℝ) ^ j0 * (2 * Real.exp 3 * √x * Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x)))
        + Real.exp 2 * √x * ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Bn C x m := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (2 ^ j0)) hlt.le]
  apply add_le_add
  · have hterm : ∀ n ∈ Finset.Ico 0 (2 ^ j0), (∫ t in (n : ℝ)..(n : ℝ) + 1,
          ‖Gker x (hlen x) ((stair x (2 ^ j0) (2 ^ J) n : ℂ) + (t : ℂ) * I)‖)
        ≤ 2 * Real.exp 3 * √x * Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [stair_out (x := x) (N0 := 2 ^ j0) (N := 2 ^ J) (n := n) (by omega)]
      refine le_trans (le_abs_self _) (integral_abs_le
        (by rw [add_sub_cancel_left, abs_one]) (by positivity) (fun t ht => ?_))
      rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at ht
      rw [abs_norm]
      have hn' : (n : ℝ) + 1 ≤ (2 : ℝ) ^ j0 := by exact_mod_cast hn.2
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact vert_crude hRH hKB hCb hLB hx hl hh (by linarith [ht.1]) (by linarith [ht.2])
    calc ∑ n ∈ Finset.Ico 0 (2 ^ j0), (∫ t in (n : ℝ)..(n : ℝ) + 1,
          ‖Gker x (hlen x) ((stair x (2 ^ j0) (2 ^ J) n : ℂ) + (t : ℂ) * I)‖)
        ≤ ∑ _n ∈ Finset.Ico 0 (2 ^ j0), (2 * Real.exp 3 * √x * Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x))) :=
          Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ j0 * (2 * Real.exp 3 * √x * Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x))) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ico] at hn
    obtain ⟨hp, hall, hTn1, hTn2, -⟩ := good_n hj0 hJ' hgood hn.1 hn.2
    rw [stair_in hn.1 hn.2]
    refine le_trans (le_abs_self _) (integral_abs_le
      (by rw [add_sub_cancel_left, abs_one])
      (mul_nonneg (by positivity) (Bn_nonneg C x n)) (fun t ht => ?_))
    rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at ht
    rw [abs_norm]
    exact vert_typ hRH hKB hTY hx hl hh hp (by linarith [ht.1]) (by linarith [ht.2])
      (hall t ht.1.le ht.2)

theorem hor_sum :
    ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ J),
        |∫ u in stair x (2 ^ j0) (2 ^ J) (n - 1)..stair x (2 ^ j0) (2 ^ J) n,
          ‖Gker x (hlen x) ((u : ℂ) + (n : ℂ) * I)‖|
      ≤ Real.exp 2 * √x * (2 : ℝ) ^ j0 * Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x))
        + Real.exp 3 * √x * (2 * ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Bn C x m) := by
  have h1 : 1 ≤ 2 ^ j0 := Nat.one_le_two_pow
  have hl0 : 0 < Real.log x := by linarith
  have hinv0 : 0 < 1 / Real.log x := by positivity
  have hinv : 1 / Real.log x ≤ 1 / 16 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  rw [← Finset.sum_Ico_consecutive _ h1 hlt.le, Finset.sum_eq_sum_Ico_succ_bot hlt]
  have hfirst : ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ j0),
      |∫ u in stair x (2 ^ j0) (2 ^ J) (n - 1)..stair x (2 ^ j0) (2 ^ J) n,
        ‖Gker x (hlen x) ((u : ℂ) + (n : ℂ) * I)‖| = 0 :=
    Finset.sum_eq_zero (fun n hn => by
      rw [Finset.mem_Ico] at hn
      rw [stair_out (x := x) (N0 := 2 ^ j0) (N := 2 ^ J) (n := n - 1) (by omega),
        stair_out (x := x) (N0 := 2 ^ j0) (N := 2 ^ J) (n := n) (by omega),
        intervalIntegral.integral_same, abs_zero])
  rw [hfirst, zero_add]
  apply add_le_add
  · obtain ⟨hp, hall, hTn1, hTn2, -⟩ := good_n hj0 hJ' hgood (n := 2 ^ j0) le_rfl hlt
    rw [stair_out (x := x) (N0 := 2 ^ j0) (N := 2 ^ J) (n := 2 ^ j0 - 1) (by omega),
      stair_in le_rfl hlt]
    have hVh := hp.V_le_half hl
    have hV144 := hp.V144
    have hVT := hp.V_le_logT
    have hTe : Real.log (Tn (2 ^ j0)) = Real.log ((2 : ℝ) ^ j0) := by rw [Tn_pow]
    rw [hTe] at hVT
    generalize (level (Tn (2 ^ j0)) (2 ^ j0) : ℝ) = V at *
    have hle : 1 / 2 + 1 / Real.log x ≤ 1 / 2 + V / Real.log x := by
      have := div_le_div_of_nonneg_right (show (1 : ℝ) ≤ V by linarith) hl0.le
      linarith
    have hV2 : V / Real.log x ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
    refine integral_abs_le ?_ (by positivity) (fun u hu => ?_)
    · rw [abs_le]; constructor <;> linarith
    · rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hu
      rw [abs_norm, ← Complex.ofReal_natCast (2 ^ j0)]
      have hN0 : ((2 ^ j0 : ℕ) : ℝ) = (2 : ℝ) ^ j0 := by norm_num
      rw [hN0]
      refine le_trans (hor_crude hRH hKB hCb hLB hx hl hh (t := (2 : ℝ) ^ j0)
        (M := (2 : ℝ) ^ j0) (one_le_pow₀ (by norm_num)) le_rfl hu.1.le hu.2 hVh) ?_
      have hexpV : Real.exp V ≤ (2 : ℝ) ^ j0 := by
        calc Real.exp V ≤ Real.exp (Real.log ((2 : ℝ) ^ j0)) := Real.exp_le_exp.mpr hVT
          _ = (2 : ℝ) ^ j0 := Real.exp_log (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpV (by positivity))
        (Real.exp_pos _).le
  · have hterm : ∀ n ∈ Finset.Ico ((2 : ℕ) ^ j0 + 1) (2 ^ J),
        |∫ u in stair x (2 ^ j0) (2 ^ J) (n - 1)..stair x (2 ^ j0) (2 ^ J) n,
          ‖Gker x (hlen x) ((u : ℂ) + (n : ℂ) * I)‖|
        ≤ Real.exp 3 * √x * (Bn C x (n - 1) + Bn C x n) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn1 : 2 ^ j0 ≤ n - 1 := by omega
      have hn2 : n - 1 < 2 ^ J := by omega
      have hn3 : 2 ^ j0 ≤ n := by omega
      obtain ⟨hp', hall', hT1', hT2', -⟩ := good_n hj0 hJ' hgood hn1 hn2
      obtain ⟨hp, hall, hT1, hT2, -⟩ := good_n hj0 hJ' hgood hn3 hn.2
      rw [stair_in hn1 hn2, stair_in hn3 hn.2]
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        have : 1 ≤ n := by omega
        push_cast [Nat.cast_sub this]; ring
      have hVh := hp.V_le_half hl
      have hVh' := hp'.V_le_half hl
      have hV144 := hp.V144
      have hV144' := hp'.V144
      have hV2 : (level (Tn n) n : ℝ) / Real.log x ≤ 1 / 2 := by
        rw [div_le_iff₀ hl0]; linarith
      have hV2' : (level (Tn (n - 1)) (n - 1) : ℝ) / Real.log x ≤ 1 / 2 := by
        rw [div_le_iff₀ hl0]; linarith
      have hV0 : 0 ≤ (level (Tn n) n : ℝ) / Real.log x := div_nonneg (by linarith) hl0.le
      have hV0' : 0 ≤ (level (Tn (n - 1)) (n - 1) : ℝ) / Real.log x :=
        div_nonneg (by linarith) hl0.le
      refine integral_abs_le ?_
        (mul_nonneg (by positivity) (add_nonneg (Bn_nonneg C x (n - 1)) (Bn_nonneg C x n)))
        (fun u hu => ?_)
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_norm, ← Complex.ofReal_natCast n]
        exact hor_typ hRH hKB hC hTY hx hl hh hp hp' (Tn_mono (Nat.sub_le n 1))
          (Tn_le_two_Tn_pred (by omega)) hT1 (by linarith) (hall n le_rfl (by linarith))
          (hall' n (by linarith) (by linarith)) hu
    calc ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j0 + 1) (2 ^ J),
          |∫ u in stair x (2 ^ j0) (2 ^ J) (n - 1)..stair x (2 ^ j0) (2 ^ J) n,
            ‖Gker x (hlen x) ((u : ℂ) + (n : ℂ) * I)‖|
        ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j0 + 1) (2 ^ J),
            Real.exp 3 * √x * (Bn C x (n - 1) + Bn C x n) := Finset.sum_le_sum hterm
      _ = Real.exp 3 * √x * (∑ n ∈ Finset.Ico ((2 : ℕ) ^ j0 + 1) (2 ^ J), Bn C x (n - 1)
            + ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j0 + 1) (2 ^ J), Bn C x n) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ Real.exp 3 * √x * (2 * ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Bn C x m) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e1 := sum_pred_le (f := Bn C x) (Bn_nonneg C x) (2 ^ j0) (2 ^ J)
          have e2 := sum_succ_le (f := Bn C x) (Bn_nonneg C x) (2 ^ j0) (2 ^ J)
          linarith

theorem top_int :
    ∫ u in stair x (2 ^ j0) (2 ^ J) (2 ^ J - 1)..cline x,
        ‖Gker x (hlen x) ((u : ℂ) + ((2 ^ J : ℕ) : ℂ) * I)‖ ≤ 2 * Real.exp 4 := by
  have hJ1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hn1 : 2 ^ j0 ≤ 2 ^ J - 1 := by omega
  have hn2 : 2 ^ J - 1 < 2 ^ J := by omega
  have hl0 : 0 < Real.log x := by linarith
  have hinv0 : 0 < 1 / Real.log x := by positivity
  have hinv : 1 / Real.log x ≤ 1 / 16 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  obtain ⟨hp, hall, hT1, hT2, -⟩ := good_n hj0 hJ' hgood hn1 hn2
  rw [stair_in hn1 hn2]
  unfold cline
  have hcast : ((2 ^ J - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ J := by
    have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this]; ring
  have hVh := hp.V_le_half hl
  have hV144 := hp.V144
  have hV2 : (level (Tn (2 ^ J - 1)) (2 ^ J - 1) : ℝ) / Real.log x ≤ 1 / 2 := by
    rw [div_le_iff₀ hl0]; linarith
  have hV0 : 0 ≤ (level (Tn (2 ^ J - 1)) (2 ^ J - 1) : ℝ) / Real.log x :=
    div_nonneg (by linarith) hl0.le
  have hx17 : 17 ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log (by linarith)] at this
    linarith
  have hTx : x ≤ Tn (2 ^ J - 1) := by nlinarith
  refine le_trans (le_abs_self _) (integral_abs_le ?_ (by positivity) (fun u hu => ?_))
  · rw [abs_le]; constructor <;> linarith
  · rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hu
    rw [abs_norm, ← Complex.ofReal_natCast (2 ^ J)]
    have hN : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by norm_num
    rw [hN]
    exact top_bound hRH hKB hTY hx hl hh hp hTx (by linarith) (by linarith) hJ
      (hall _ (by linarith) (by linarith)) hu.1.le hu.2

theorem core_bound (hCD : ContourBound) :
    |(∫ t in (0 : ℝ)..((2 ^ J : ℕ) : ℝ),
        Gker x (hlen x) ((cline x : ℂ) + (t : ℂ) * I)).re|
      ≤ ((2 : ℝ) ^ j0 * (2 * Real.exp 3 * √x * Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x)))
          + Real.exp 2 * √x * ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Bn C x m)
        + (Real.exp 2 * √x * (2 : ℝ) ^ j0 * Real.exp (Cb * Real.log ((2 : ℝ) ^ j0 + 3) * Real.log (3 * Real.log x))
          + Real.exp 3 * √x * (2 * ∑ m ∈ Finset.Ico (2 ^ j0) (2 ^ J), Bn C x m))
        + 2 * Real.exp 4 := by
  have hl0 : 0 < Real.log x := by linarith
  have hinv0 : 0 < 1 / Real.log x := by positivity
  have hc1 : 1 < cline x := by unfold cline; linarith
  have hσ : ∀ n, 1 / 2 < stair x (2 ^ j0) (2 ^ J) n ∧ stair x (2 ^ j0) (2 ^ J) n ≤ cline x := by
    intro n
    unfold cline
    by_cases hn : 2 ^ j0 ≤ n ∧ n < 2 ^ J
    · obtain ⟨hp, -⟩ := good_n hj0 hJ' hgood hn.1 hn.2
      rw [stair_in hn.1 hn.2]
      have hVh := hp.V_le_half hl
      have hV144 := hp.V144
      have hV2 : (level (Tn n) n : ℝ) / Real.log x ≤ 1 / 2 := by
        rw [div_le_iff₀ hl0]; linarith
      have hV0 : 0 < (level (Tn n) n : ℝ) / Real.log x := div_pos (by linarith) hl0
      constructor <;> linarith
    · rw [stair_out hn]
      constructor <;> linarith
  have h := hCD x (hlen x) (cline x) (2 ^ J) (stair x (2 ^ j0) (2 ^ J)) (by linarith) (hlen_pos hx) hc1
    Nat.one_le_two_pow hσ
  exact le_trans h (add_le_add (add_le_add (vert_sum hRH hKB hCb hLB hC hTY hx hl hh hj0 hJ hJ' hgood hlt)
    (hor_sum hRH hKB hCb hLB hC hTY hx hl hh hj0 hJ hJ' hgood hlt)) (top_int hRH hKB hCb hLB hC hTY hx hl hh hj0 hJ hJ' hgood hlt))

end

end MertensSound.FS
