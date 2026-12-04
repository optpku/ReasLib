/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic bounds derived from norm intervals

This module packages elementary interval arithmetic for quantities controlled
by the norm of a vector.  The results are independent of any optimization
algorithm.
-/

public section

/-- Squaring a nonnegative norm interval preserves its endpoint ordering. -/
theorem normSq_mem_Icc_of_norm_mem_Icc
    {E : Type*} [SeminormedAddCommGroup E]
    {s : E} {r c C : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hstep : ‖s‖ ∈ Set.Icc (c * r) (C * r)) :
    ‖s‖ ^ 2 ∈ Set.Icc ((c * r) ^ 2) ((C * r) ^ 2) := by
  have hcr : 0 ≤ c * r := mul_nonneg hc hr
  have hCr : 0 ≤ C * r := mul_nonneg hC hr
  constructor
  · nlinarith [hstep.1, norm_nonneg s]
  · nlinarith [hstep.2, norm_nonneg s]

/-- A norm interval and a quadratic comparison in that norm give a quadratic
interval at the underlying scale. -/
theorem quadraticQuantity_mem_Icc_of_norm_mem_Icc
    {E : Type*} [SeminormedAddCommGroup E]
    {s : E} {r c C α β q : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hstep : ‖s‖ ∈ Set.Icc (c * r) (C * r))
    (hquadratic : q ∈ Set.Icc (α * ‖s‖ ^ 2) (β * ‖s‖ ^ 2)) :
    q ∈ Set.Icc ((α * c ^ 2) * r ^ 2) ((β * C ^ 2) * r ^ 2) := by
  have hsquare := normSq_mem_Icc_of_norm_mem_Icc hr hc hC hstep
  constructor
  · calc
      (α * c ^ 2) * r ^ 2 = α * (c * r) ^ 2 := by ring
      _ ≤ α * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_left hsquare.1 hα
      _ ≤ q := hquadratic.1
  · calc
      q ≤ β * ‖s‖ ^ 2 := hquadratic.2
      _ ≤ β * (C * r) ^ 2 := mul_le_mul_of_nonneg_left hsquare.2 hβ
      _ = (β * C ^ 2) * r ^ 2 := by ring

/-- Separate positive norm and decrease intervals give a uniform interval for
their squared-norm-to-decrease ratio. -/
theorem squaredNorm_div_mem_Icc_of_norm_mem_Icc
    {E : Type*} [SeminormedAddCommGroup E]
    {s : E} {r c C cq CQ q : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hcq : 0 < cq) (hCQ : 0 < CQ)
    (hstep : ‖s‖ ∈ Set.Icc (c * r) (C * r))
    (hdecrease : q ∈ Set.Icc (cq * r ^ 2) (CQ * r ^ 2)) :
    ‖s‖ ^ 2 / q ∈ Set.Icc (c ^ 2 / CQ) (C ^ 2 / cq) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hq : 0 < q := lt_of_lt_of_le (mul_pos hcq hr2) hdecrease.1
  have hcr : 0 ≤ c * r := mul_nonneg hc hr.le
  have hCr : 0 ≤ C * r := mul_nonneg hC hr.le
  have hnormSqLower : (c * r) ^ 2 ≤ ‖s‖ ^ 2 := by
    nlinarith [hstep.1, norm_nonneg s]
  have hnormSqUpper : ‖s‖ ^ 2 ≤ (C * r) ^ 2 := by
    nlinarith [hstep.2, norm_nonneg s]
  have hlowCoeff : 0 ≤ c ^ 2 / CQ := div_nonneg (sq_nonneg c) hCQ.le
  have hhighCoeff : 0 ≤ C ^ 2 / cq := div_nonneg (sq_nonneg C) hcq.le
  constructor
  · apply (le_div_iff₀ hq).2
    calc
      (c ^ 2 / CQ) * q ≤ (c ^ 2 / CQ) * (CQ * r ^ 2) :=
        mul_le_mul_of_nonneg_left hdecrease.2 hlowCoeff
      _ = (c * r) ^ 2 := by
        field_simp [ne_of_gt hCQ]
      _ ≤ ‖s‖ ^ 2 := hnormSqLower
  · apply (div_le_iff₀ hq).2
    calc
      ‖s‖ ^ 2 ≤ (C * r) ^ 2 := hnormSqUpper
      _ = (C ^ 2 / cq) * (cq * r ^ 2) := by
        field_simp [ne_of_gt hcq]
      _ ≤ (C ^ 2 / cq) * q :=
        mul_le_mul_of_nonneg_left hdecrease.1 hhighCoeff

/-- If `μ > 0` and `M ≥ 0`, a quadratic lower bound with coefficient `μ / 2` and a linear
upper bound with coefficient `M` on the objective gap `f x₀ - f xStar` imply
`‖x₀ - xStar‖ ≤ 2 * M / μ`. -/
-- The gap bounds give `(μ / 2) * d² ≤ M * d` for `d = ‖x₀ - xStar‖`.
-- If `d = 0`, the bound follows from the coefficient signs. Otherwise cancel the positive `d`.
theorem norm_sub_le_two_mul_div_of_growth_bounds
    {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {μ M : ℝ} {x₀ xStar : E}
    (hμ : 0 < μ)
    (hM : 0 ≤ M)
    (hquad : (μ / 2) * ‖x₀ - xStar‖ ^ (2 : ℕ) ≤ f x₀ - f xStar)
    (hLip : f x₀ - f xStar ≤ M * ‖x₀ - xStar‖) :
    ‖x₀ - xStar‖ ≤ 2 * M / μ := by
  let d : ℝ := ‖x₀ - xStar‖
  change d ≤ 2 * M / μ
  have hbound : (μ / 2) * d ^ (2 : ℕ) ≤ M * d := hquad.trans hLip
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  by_cases hd : d = 0
  · rw [hd]
    exact div_nonneg (mul_nonneg (by norm_num) hM) hμ.le
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (fun h => hd h.symm)
    have hhalf : (μ / 2) * d ≤ M := by
      have hmul : ((μ / 2) * d) * d ≤ M * d := by
        simpa [pow_two, mul_assoc] using hbound
      exact le_of_mul_le_mul_right hmul hd_pos
    rw [le_div_iff₀ hμ]
    nlinarith

/-- For every real weight `α`, the square of `‖x‖ + ‖y‖` multiplied by `α * (1 - α)` is
bounded above by the affine combination of `‖x‖²` and `‖y‖²` with weights `α` and `1 - α`.
The right-hand side minus the left-hand side is `(α * ‖x‖ - (1 - α) * ‖y‖)^2`. -/
theorem weighted_norm_sum_sq_le
    {E : Type*} [SeminormedAddGroup E] (x y : E) (α : ℝ) :
    α * (1 - α) * (‖x‖ + ‖y‖) ^ 2 ≤ α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 := by
  nlinarith [sq_nonneg (α * ‖x‖ - (1 - α) * ‖y‖)]

/-- For `α ∈ [0, 1]`, the weighted squared distance `α * (1 - α) * ‖x - y‖²` is bounded
above by the same weight times the square of `‖x‖ + ‖y‖`. Square the triangle inequality
and multiply by the nonnegative factor `α * (1 - α)`. -/
theorem weighted_norm_sub_sq_le
    {E : Type*} [SeminormedAddGroup E] (x y : E) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α * (1 - α) * ‖x - y‖ ^ 2 ≤ α * (1 - α) * (‖x‖ + ‖y‖) ^ 2 := by
  have hα0 : 0 ≤ α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (norm_sub_le x y)
  exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hα0 h1α)

/-- For `α ∈ [0, 1]`, the weighted squared distance is bounded by the intermediate
weighted square of `‖x‖ + ‖y‖`, which is bounded by the convex combination of `‖x‖²` and
`‖y‖²` with weights `α` and `1 - α`. -/
theorem weighted_norm_sq_bounds
    {E : Type*} [SeminormedAddGroup E] (x y : E) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α * (1 - α) * ‖x - y‖ ^ 2 ≤ α * (1 - α) * (‖x‖ + ‖y‖) ^ 2 ∧
      α * (1 - α) * (‖x‖ + ‖y‖) ^ 2 ≤ α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 := by
  exact ⟨weighted_norm_sub_sq_le x y α hα, weighted_norm_sum_sq_le x y α⟩
