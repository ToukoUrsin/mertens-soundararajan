/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import MertensSound.Basic

/-!
# FS: levels, dyadic scale, and the size function Efun
-/

namespace MertensSound.FS

open Real

/-- Lower end of the range of levels: ⌈(log log T)²⌉. -/
noncomputable def Vlo (T : ℝ) : ℕ := ⌈Real.log (Real.log T) ^ 2⌉₊

/-- Upper end of the range of levels: ⌈log T / log log T⌉. -/
noncomputable def Vhi (T : ℝ) : ℕ := ⌈Real.log T / Real.log (Real.log T)⌉₊

/-- Every point of [n, n+1] is V-typical of order T. -/
def AllTyp (T : ℝ) (V n : ℕ) : Prop :=
  ∀ t : ℝ, (n : ℝ) ≤ t → t ≤ (n : ℝ) + 1 → Typical T (V : ℝ) t

open Classical in
/-- The level of the interval [n, n+1]: the least V ≥ Vlo T such that all its points are
V-typical. -/
noncomputable def level (T : ℝ) (n : ℕ) : ℕ :=
  if h : ∃ V : ℕ, Vlo T ≤ V ∧ AllTyp T V n then Nat.find h else Vlo T

theorem level_spec {T : ℝ} {n : ℕ} (h : ∃ V : ℕ, Vlo T ≤ V ∧ AllTyp T V n) :
    Vlo T ≤ level T n ∧ AllTyp T (level T n) n := by
  classical
  unfold level
  rw [dif_pos h]
  exact Nat.find_spec h

theorem level_le {T : ℝ} {n V : ℕ} (hV : Vlo T ≤ V) (hA : AllTyp T V n) : level T n ≤ V := by
  classical
  have h : ∃ V : ℕ, Vlo T ≤ V ∧ AllTyp T V n := ⟨V, hV, hA⟩
  unfold level
  rw [dif_pos h]
  exact Nat.find_min' h ⟨hV, hA⟩

theorem level_pred {T : ℝ} {n V₀ : ℕ} (hlev : level T n = V₀ + 1) (hV₀ : Vlo T ≤ V₀) :
    ∃ t : ℝ, (n : ℝ) ≤ t ∧ t ≤ (n : ℝ) + 1 ∧ ¬ Typical T (V₀ : ℝ) t := by
  by_contra hcon
  push_neg at hcon
  have : level T n ≤ V₀ := level_le hV₀ (fun t h1 h2 => hcon t h1 h2)
  omega

/-- The dyadic scale of n: the power of two T with T ≤ n < 2T. -/
noncomputable def Tn (n : ℕ) : ℝ := (2 : ℝ) ^ Nat.log 2 n

theorem Tn_pos (n : ℕ) : 0 < Tn n := by unfold Tn; positivity

theorem Tn_le {n : ℕ} (hn : 1 ≤ n) : Tn n ≤ n := by
  unfold Tn
  have := Nat.pow_log_le_self 2 (x := n) (by omega)
  exact_mod_cast this

theorem succ_le_two_Tn (n : ℕ) : (n : ℝ) + 1 ≤ 2 * Tn n := by
  unfold Tn
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have h2 : n + 1 ≤ 2 * 2 ^ Nat.log 2 n := by
    rw [Nat.succ_eq_add_one, pow_succ] at this; omega
  exact_mod_cast h2

theorem Tn_mono {m n : ℕ} (h : m ≤ n) : Tn m ≤ Tn n := by
  unfold Tn
  exact pow_le_pow_right₀ (by norm_num) (Nat.log_mono_right h)

theorem Tn_le_two_Tn_pred {n : ℕ} (hn : 2 ≤ n) : Tn n ≤ 2 * Tn (n - 1) := by
  have h1 := Tn_le (n := n) (by omega)
  have h2 := succ_le_two_Tn (n - 1)
  have h3 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have : 1 ≤ n := by omega
    push_cast [Nat.cast_sub this]; ring
  linarith

theorem Tn_pow (j : ℕ) : Tn (2 ^ j) = (2 : ℝ) ^ j := by
  unfold Tn
  rw [Nat.log_pow (by norm_num)]

/-- The bound for 1/|ζ| times the kernel factor at level V:
exp(V·max(0, log(log x / log T)) + 3 V log log V + C V). -/
noncomputable def Efun (C x T V : ℝ) : ℝ :=
  Real.exp (V * max 0 (Real.log (Real.log x / Real.log T)) + 3 * V * Real.log (Real.log V) + C * V)

theorem Efun_pos (C x T V : ℝ) : 0 < Efun C x T V := Real.exp_pos _

theorem re_mk (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp

theorem im_mk (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp

theorem abs_le_norm_mk (σ t : ℝ) : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
  have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
  rwa [im_mk] at this

theorem abs_re_le_norm_mk (σ t : ℝ) : |σ| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
  have := Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
  rwa [re_mk] at this

end MertensSound.FS
