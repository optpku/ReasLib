/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# Split-coordinate contraction estimates

The norm estimate combines the triangle inequality, the stable-fiber estimate,
and the inverse-center estimate into a two-coordinate contraction coefficient.
The nonnegative real coefficient can be used in contraction and fixed-point APIs.
-/

public section

open scoped NNReal

namespace LocalCutoff.GraphTransform

/-- The nonnegative contraction coefficient associated with a coordinate split. -/
noncomputable def rate (lower linearRate stableCenter stableFiber centerFiber slope : ℝ≥0) : ℝ≥0 :=
  (linearRate + stableFiber) +
    (stableCenter + (linearRate + stableFiber) * slope) * lower⁻¹ * centerFiber

/-- The contraction coefficient is the sum of the direct stable term and the term caused
by variation of the inverse center parameter. -/
theorem rate_def (lower linearRate stableCenter stableFiber centerFiber slope : ℝ≥0) :
    rate lower linearRate stableCenter stableFiber centerFiber slope =
      (linearRate + stableFiber) +
        (stableCenter + (linearRate + stableFiber) * slope) * lower⁻¹ * centerFiber := by
  rfl

end LocalCutoff.GraphTransform

namespace SplitContraction

noncomputable section

/-- The real-valued coefficient produced by a linear/stable-fiber split and an
inverse-center estimate. -/
def rateReal (lower linearRate stableCenter stableFiber centerFiber slope : ℝ) : ℝ :=
  (linearRate + stableFiber) +
    (stableCenter + (linearRate + stableFiber) * slope) * lower⁻¹ * centerFiber

/-- A coordinate split bounds the output displacement by the standard rate times
the input discrepancy. -/
theorem norm_add_sub_le_of_split_estimates
    {E : Type*} [NormedAddCommGroup E]
    {a b r s z w : E} {u v D : ℝ}
    {lower linearRate stableCenter stableFiber centerFiber slope : ℝ}
    (hlinear : ‖a - b‖ ≤ linearRate * ‖z - w‖)
    (hstable : ‖r - s‖ ≤ stableCenter * |u - v| + stableFiber * ‖z - w‖)
    (hgraph : ‖z - w‖ ≤ slope * |u - v| + D)
    (hinverse : |u - v| ≤ lower⁻¹ * centerFiber * D)
    (hlinear_nonneg : 0 ≤ linearRate)
    (hstableCenter_nonneg : 0 ≤ stableCenter)
    (hstableFiber_nonneg : 0 ≤ stableFiber)
    (hslope_nonneg : 0 ≤ slope) :
    ‖(a + r) - (b + s)‖ ≤
      rateReal lower linearRate stableCenter stableFiber centerFiber slope * D := by
  have hbase_nonneg : 0 ≤ linearRate + stableFiber := by
    exact add_nonneg hlinear_nonneg hstableFiber_nonneg
  have hcenter_nonneg :
      0 ≤ stableCenter + (linearRate + stableFiber) * slope := by
    exact add_nonneg hstableCenter_nonneg (mul_nonneg hbase_nonneg hslope_nonneg)
  have hgraph_scaled :
      (linearRate + stableFiber) * ‖z - w‖ ≤
        (linearRate + stableFiber) * (slope * |u - v| + D) := by
    exact mul_le_mul_of_nonneg_left hgraph hbase_nonneg
  have hinverse_scaled :
      (stableCenter + (linearRate + stableFiber) * slope) * |u - v| ≤
        (stableCenter + (linearRate + stableFiber) * slope) *
          (lower⁻¹ * centerFiber * D) := by
    exact mul_le_mul_of_nonneg_left hinverse hcenter_nonneg
  calc
    ‖(a + r) - (b + s)‖ ≤ ‖a - b‖ + ‖r - s‖ := by
      rw [add_sub_add_comm]
      exact norm_add_le _ _
    _ ≤ linearRate * ‖z - w‖ +
        (stableCenter * |u - v| + stableFiber * ‖z - w‖) :=
      add_le_add hlinear hstable
    _ = stableCenter * |u - v| + (linearRate + stableFiber) * ‖z - w‖ := by
      ring
    _ ≤ stableCenter * |u - v| +
        (linearRate + stableFiber) * (slope * |u - v| + D) := by
      exact add_le_add (le_refl _) hgraph_scaled
    _ = (stableCenter + (linearRate + stableFiber) * slope) * |u - v| +
        (linearRate + stableFiber) * D := by
      ring
    _ ≤ (stableCenter + (linearRate + stableFiber) * slope) *
          (lower⁻¹ * centerFiber * D) +
        (linearRate + stableFiber) * D := by
      exact add_le_add hinverse_scaled (le_refl _)
    _ = rateReal lower linearRate stableCenter stableFiber centerFiber slope * D := by
      dsimp only [rateReal]
      ring

/-- Coercing `LocalCutoff.GraphTransform.rate` to `ℝ` exposes the corresponding real coefficient. -/
theorem coe_rate (lower linearRate stableCenter stableFiber centerFiber slope : ℝ≥0) :
    (LocalCutoff.GraphTransform.rate lower linearRate stableCenter stableFiber centerFiber slope : ℝ) =
      rateReal (lower : ℝ) (linearRate : ℝ) (stableCenter : ℝ)
        (stableFiber : ℝ) (centerFiber : ℝ) (slope : ℝ) := by
  simp only [LocalCutoff.GraphTransform.rate_def, rateReal, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_inv]

/-- Component budgets imply an upper bound for the split contraction coefficient. -/
theorem rate_le_of_component_budgets
    (lower linearRate stableCenter stableFiber centerFiber slope base coupling : ℝ≥0)
    (hbase : linearRate + stableFiber ≤ base)
    (hcoupling :
      (stableCenter + (linearRate + stableFiber) * slope) * lower⁻¹ * centerFiber ≤ coupling) :
    LocalCutoff.GraphTransform.rate lower linearRate stableCenter stableFiber centerFiber slope ≤ base + coupling := by
  rw [LocalCutoff.GraphTransform.rate_def]
  exact add_le_add hbase hcoupling

/-- If the direct and coupling budgets sum to less than one, the split rate is less than one. -/
theorem rate_lt_one_of_component_budgets
    (lower linearRate stableCenter stableFiber centerFiber slope base coupling : ℝ≥0)
    (hbase : linearRate + stableFiber ≤ base)
    (hcoupling :
      (stableCenter + (linearRate + stableFiber) * slope) * lower⁻¹ * centerFiber ≤ coupling)
    (hbudget : base + coupling < 1) :
    LocalCutoff.GraphTransform.rate lower linearRate stableCenter stableFiber centerFiber slope < 1 := by
  exact (rate_le_of_component_budgets lower linearRate stableCenter stableFiber
    centerFiber slope base coupling hbase hcoupling).trans_lt hbudget

end

end SplitContraction
