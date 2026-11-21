/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import ReasLib.Algebra.Ring.Identities
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-- The function `x ↦ x * Real.log x - x² / 2` is convex on the closed unit interval. -/
lemma convexOn_mul_log_sub_half_sq :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ x * Real.log x - x ^ (2 : ℕ) / 2) := by
  let f : ℝ → ℝ := fun x : ℝ ↦ x * Real.log x - x ^ (2 : ℕ) / 2
  let f' : ℝ → ℝ := fun x : ℝ ↦ Real.log x + 1 - x
  let f'' : ℝ → ℝ := fun x : ℝ ↦ x⁻¹ - 1
  change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f
  refine
    convexOn_of_hasDerivWithinAt2_nonneg
      (D := Set.Icc (0 : ℝ) 1) (f := f) (f' := f') (f'' := f'')
      (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_ ?_
  · -- Continuity combines the standard `x log x` extension at `0` with polynomial continuity.
    have hMulLog : Continuous fun x : ℝ ↦ x * Real.log x := Real.continuous_mul_log
    have hSquare : Continuous fun x : ℝ ↦ x ^ (2 : ℕ) / 2 := by
      continuity
    simpa [f] using! (hMulLog.sub hSquare).continuousOn
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa using! hx
    have hx0 : x ≠ 0 := hx'.1.ne'
    -- Differentiate the entropy term and the quadratic correction separately.
    have hMulLog :
        HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x :=
      Real.hasDerivAt_mul_log hx0
    have hSquare :
        HasDerivAt (fun y : ℝ ↦ y ^ (2 : ℕ) / 2) x x := by
      simpa [pow_two] using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    simpa [f, f', sub_eq_add_neg] using! (hMulLog.sub hSquare).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa using! hx
    have hx0 : x ≠ 0 := hx'.1.ne'
    -- The derivative `log x + 1 - x` has derivative `x⁻¹ - 1` on `(0,1)`.
    have hDeriv :
        HasDerivAt (fun y : ℝ ↦ Real.log y + 1 - y) (x⁻¹ - 1) x := by
      simpa [sub_eq_add_neg] using!
        (((Real.hasDerivAt_log hx0).add_const (1 : ℝ)).sub (hasDerivAt_id x))
    simpa [f', f''] using! hDeriv.hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa using! hx
    have hInv : 1 ≤ x⁻¹ := (one_le_inv₀ hx'.1).2 (le_of_lt hx'.2)
    exact sub_nonneg.mpr hInv

/-- The Jensen gap of `x * Real.log x` on the unit interval is at least half the weighted squared difference. -/
lemma coordEntropyGap_ge_weightedSquareDefect
    {u v a b : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a * u + b * v) * Real.log (a * u + b * v)) + (a * b / 2) * (u - v) ^ (2 : ℕ) ≤
      a * (u * Real.log u) + b * (v * Real.log v) := by
  -- Apply convexity of the scalar entropy correction at the weighted midpoint.
  have hconv := convexOn_mul_log_sub_half_sq.2 hu hv ha hb hab
  simp only [smul_eq_mul] at hconv
  -- Rewrite the quadratic correction in the same normal form as the convexity inequality.
  have hsq :=
    congrArg (fun t : ℝ ↦ t / 2) (weighted_square_defect_eq (a := a) (b := b) (u := u) (v := v) hab)
  -- Rearranging the two scalar identities leaves exactly the desired Jensen gap.
  linarith

/-- For positive `a, b ≤ 1`, the logarithmic gap dominates the squared coordinate gap:
`(a - b)² ≤ (a - b) * (log a - log b)`. -/
theorem Real.sq_sub_le_sub_mul_log_sub
    {a b : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_le_one : a ≤ 1) (hb_le_one : b ≤ 1) :
    (a - b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b) := by
  by_cases hba : b ≤ a
  · -- On `(0, 1]`, `t ↦ log t - t` is increasing, so the log gap dominates the coordinate gap.
    have hratio_ge : 1 ≤ a / b := by
      rwa [one_le_div hb_pos]
    have hratio_nonneg : 0 ≤ Real.log (a / b) := Real.log_nonneg hratio_ge
    have hscaled :
        a * (1 - (a / b)⁻¹) ≤ a * Real.log (a / b) := by
      exact mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (div_pos ha_pos hb_pos))
        ha_pos.le
    have hgap_le_log : a - b ≤ Real.log (a / b) := by
      have hscaled' : a * Real.log (a / b) ≤ Real.log (a / b) := by
        nlinarith
      have hleft : a * (1 - (a / b)⁻¹) = a - b := by
        field_simp [ha_pos.ne', hb_pos.ne']
      linarith
    have hgap_le : a - b ≤ Real.log a - Real.log b := by
      simpa [Real.log_div ha_pos.ne' hb_pos.ne'] using hgap_le_log
    have hgap_nonneg : 0 ≤ a - b := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgap_le hgap_nonneg
    simpa [pow_two] using hmul
  · -- The opposite order is symmetric.
    have hab : a ≤ b := le_of_not_ge hba
    have hratio_ge : 1 ≤ b / a := by
      rwa [one_le_div ha_pos]
    have hratio_nonneg : 0 ≤ Real.log (b / a) := Real.log_nonneg hratio_ge
    have hscaled :
        b * (1 - (b / a)⁻¹) ≤ b * Real.log (b / a) := by
      exact mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos))
        hb_pos.le
    have hgap_le_log : b - a ≤ Real.log (b / a) := by
      have hscaled' : b * Real.log (b / a) ≤ Real.log (b / a) := by
        nlinarith
      have hleft : b * (1 - (b / a)⁻¹) = b - a := by
        field_simp [ha_pos.ne', hb_pos.ne']
      linarith
    have hlog_le_gap : Real.log a - Real.log b ≤ a - b := by
      have hgap_le' : b - a ≤ Real.log b - Real.log a := by
        simpa [Real.log_div hb_pos.ne' ha_pos.ne'] using hgap_le_log
      linarith
    have hgap_nonpos : a - b ≤ 0 := by
      linarith
    have hmul := mul_le_mul_of_nonpos_left hlog_le_gap hgap_nonpos
    simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hmul
