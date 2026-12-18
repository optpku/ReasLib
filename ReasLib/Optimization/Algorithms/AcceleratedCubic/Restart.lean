/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block lengths for cubic restart

The length used by Nesterov (4.2.54) also gives a uniform contraction with
a gap coefficient of 14. All counts below include the integer roundings.
-/

public section

noncomputable section

namespace AcceleratedCubic

/-- The rounded block length controls the product of three consecutive weights. -/
theorem block_length {L σ : ℝ} (hσ : 0 < σ) (hL : 2 * σ ≤ L)
    {m : ℕ} (hm : m = ⌈(24 * Real.exp 1 * L / σ) ^ (1 / 3 : ℝ)⌉₊) :
    3 ≤ m ∧
    (m : ℝ) ≤ 6 * (L / σ) ^ (1 / 3 : ℝ) ∧
    60 * L ≤ σ * ((m : ℝ) * (m + 1) * (m + 2)) := by
  have hp : 0 < L := by linarith
  let u := (24 * Real.exp 1 * L / σ) ^ (1 / 3 : ℝ)
  let v := (L / σ) ^ (1 / 3 : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hu3 : u ^ 3 = 24 * Real.exp 1 * L / σ := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hv3 : v ^ 3 = L / σ := by
    unfold v
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h₁ : 1 ≤ v := by
    apply (pow_le_pow_iff_left₀ zero_le_one hv.le (show 3 ≠ 0 by decide)).mp
    rw [one_pow, hv3, le_div_iff₀ hσ]
    linarith
  have h₂ : u ≤ 5 * v := by
    apply (pow_le_pow_iff_left₀ hu.le (by positivity) (show 3 ≠ 0 by decide)).mp
    rw [hu3, mul_pow, hv3, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hσ.le
    linarith only [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hp.le, hp]
  have hm₁ : u ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil u
  have hm₂ : (m : ℝ) < u + 1 := by rw [hm]; exact Nat.ceil_lt_add_one hu.le
  have hlo : 60 * L ≤ σ * (m : ℝ) ^ 3 := by
    have hh := pow_le_pow_left₀ hu.le hm₁ 3
    rw [hu3, div_le_iff₀ hσ] at hh
    linarith only [hh, mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le hp.le, hp]
  refine ⟨?_, by change (m : ℝ) ≤ 6 * v; linarith, hlo.trans ?_⟩
  · by_contra! h
    have hb : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    linarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) hb 3) hσ.le]
  · apply mul_le_mul_of_nonneg_left _ hσ.le
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Combining a cubic growth inequality and a one-block gap estimate yields
a contraction in the distance itself. -/
theorem contract {L σ d e A g : ℝ} (hL : 0 < L) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hA : 0 < A) (hsize : 60 * L ≤ σ * A)
    (hlo : σ / 3 * e ^ 3 ≤ g) (hhi : g ≤ 14 * L * d ^ 3 / A) :
    e ≤ (9 / 10 : ℝ) * d := by
  have hh := (le_div_iff₀ hA).mp (hlo.trans hhi)
  apply (pow_le_pow_iff_left₀ he (by positivity) (show 3 ≠ 0 by decide)).mp
  apply le_of_mul_le_mul_left _ hL
  linarith only [hh, mul_le_mul_of_nonneg_right hsize (pow_nonneg he 3),
    mul_nonneg hL.le (pow_nonneg hd 3)]

/-- A short block can be checked by comparing the unrounded parameters. -/
theorem block_length_le {L σ : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    {m M : ℕ} (hm : m = ⌈(24 * Real.exp 1 * L / σ) ^ (1 / 3 : ℝ)⌉₊)
    (hc : 24 * Real.exp 1 * L ≤ σ * (M : ℝ) ^ 3) : m ≤ M := by
  rw [hm, Nat.ceil_le]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  rwa [div_le_iff₀ hσ, mul_comm _ σ]

/-- It suffices to establish contraction on a finite prefix of the sequence. -/
theorem enter_until {e : ℕ → ℝ}
    (hc : ∀ k : ℕ, (k : ℝ) ≤ 1 + max 0 (Real.log (e 0) / Real.log (10 / 9)) →
      e (k + 1) ≤ (9 / 10 : ℝ) * e k) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + max 0 (Real.log (e 0) / Real.log (10 / 9)) ∧ e k ≤ 1 := by
  by_cases h : e 0 ≤ 1
  · exact ⟨0, by simpa using show (0 : ℝ) ≤ 1 + max 0 (Real.log (e 0) / Real.log (10 / 9)) by positivity, h⟩
  have h₀ := lt_of_not_ge h
  let t := Real.log (e 0) / Real.log (10 / 9)
  have ht : 0 < t := div_pos (Real.log_pos h₀) (Real.log_pos (by norm_num))
  let k : ℕ := ⌈t⌉₊
  have hk : (k : ℝ) ≤ 1 + max 0 t := by
    rw [max_eq_right ht.le, add_comm]
    exact (Nat.ceil_lt_add_one ht.le).le
  have hbound (n : ℕ) (hn : n ≤ k) : e n * (10 / 9) ^ n ≤ e 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hn' := Nat.le_of_succ_le hn
      have ht' : (n : ℝ) ≤ 1 + max 0 t := le_trans (by exact_mod_cast hn') hk
      linarith only [ih hn', mul_le_mul_of_nonneg_right (hc n ht')
        (show 0 ≤ (10 / 9 : ℝ) ^ n by positivity)]
  refine ⟨k, hk, ?_⟩
  · have hpow : e 0 ≤ (10 / 9 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow
        (show (1 : ℝ) < 10 / 9 by norm_num) (lt_trans zero_lt_one h₀)]
      exact Nat.le_ceil t
    apply le_of_mul_le_mul_right _ (show 0 < (10 / 9 : ℝ) ^ k by positivity)
    simpa only [one_mul] using (hbound k le_rfl).trans hpow

/-- A contraction by 9/10 needs at most this many blocks to reach scaled radius one. -/
theorem enter {e : ℕ → ℝ}
    (hc : ∀ k, e (k + 1) ≤ (9 / 10 : ℝ) * e k) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + max 0 (Real.log (e 0) / Real.log (10 / 9)) ∧ e k ≤ 1 :=
  enter_until (fun k _ => hc k)

end AcceleratedCubic
