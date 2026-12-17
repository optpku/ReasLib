/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing logarithmic penalties from affine gap estimates
-/

public section

/-- Extrapolate an affine bound on a segment with logarithmic barrier cost.
The estimate is pointwise, so no maximum on the open segment is required. -/
theorem Real.le_of_affine_log_barrier_bound {a b A c d : ℝ}
    (hc : 0 < c) (hbase : A - a ≤ c * d)
    (h : ∀ α ∈ Set.Ico (0 : ℝ) 1,
      (1 - α) * a + α * b ≤ A - c * Real.log (1 - α)) :
    b ≤ A + c * (1 + 2 * Real.log (1 + Real.sqrt d)) := by
  have ha : a ≤ A := by simpa using h 0 ⟨le_rfl, zero_lt_one⟩
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr ha).trans hbase) hc
  have hl : 0 ≤ Real.log (1 + Real.sqrt d) := Real.log_nonneg
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  by_contra! hbad
  have hba : c < b - a := by nlinarith [mul_nonneg hc.le hl]
  let q := (b - a) / c
  have hq : 1 < q := (one_lt_div hc).mpr hba
  have hq0 := zero_lt_one.trans hq
  have hinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hα := h (1 - q⁻¹) ⟨sub_nonneg.mpr hinv.le, sub_lt_self _ (inv_pos.mpr hq0)⟩
  rw [sub_sub_cancel, Real.log_inv] at hα
  have hqc : q * c = b - a := div_mul_cancel₀ _ hc.ne'
  have he : q⁻¹ * (b - a) = c := by
    rw [← hqc, inv_mul_cancel_left₀ hq0.ne']
  have hb : b ≤ A + c * (1 + Real.log q) := by linarith only [he, hα]
  have hqbound : q ≤ d + 1 + Real.log q :=
    le_of_mul_le_mul_right (by linarith only [hb, hqc, hbase]) hc
  have hs := Real.sqrt_pos_of_pos hq0
  have hlog : Real.log q = 2 * Real.log (Real.sqrt q) := by
    rw [Real.log_sqrt hq0.le]
    ring
  have hs_bound : (Real.sqrt q - 1) ^ 2 ≤ d := by
    nlinarith only [hlog, hqbound, Real.log_le_sub_one_of_pos hs, Real.sq_sqrt hq0.le]
  have hr : Real.sqrt q ≤ 1 + Real.sqrt d := by
    have hh := Real.sqrt_le_sqrt hs_bound
    rw [Real.sqrt_sq_eq_abs] at hh
    linarith [le_abs_self (Real.sqrt q - 1)]
  have hl' := Real.log_le_log hs hr
  have hl'' : 1 + Real.log q ≤ 1 + 2 * Real.log (1 + Real.sqrt d) := by
    linarith only [hlog, hl']
  exact hbad.not_ge (hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hl'' hc.le) A))
