/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Linear growth and integrability of Lipschitz maps

The norm of a Lipschitz map grows at most linearly in the distance to a reference point.
For real-valued maps, this yields integrability under a finite measure with integrable distance
to that point.
-/

public section

open MeasureTheory
open scoped NNReal

namespace LipschitzWith

/-- For a `K`-Lipschitz map into a seminormed additive commutative group, the norm at `x` is
bounded by the norm at `a` plus `K` times the distance from `x` to `a`. -/
theorem norm_le_add_mul_dist {α E : Type*} [PseudoMetricSpace α] [SeminormedAddCommGroup E]
    {K : ℝ≥0} {f : α → E} (hf : LipschitzWith K f) (a x : α) :
    ‖f x‖ ≤ ‖f a‖ + (K : ℝ) * dist x a := by
  calc
    ‖f x‖ = ‖(f x - f a) + f a‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f a‖ + ‖f a‖ := norm_add_le _ _
    _ = ‖f a‖ + dist (f x) (f a) := by rw [dist_eq_norm, add_comm]
    _ ≤ ‖f a‖ + (K : ℝ) * dist x a := add_le_add le_rfl (hf.dist_le_mul x a)

/-- A real-valued Lipschitz map on a pseudometric space with measurable opens is integrable
against a finite measure if the distance to a reference point `a` is integrable. -/
theorem integrable_of_integrable_dist {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {K : ℝ≥0} {f : α → ℝ}
    (hf : LipschitzWith K f) (a : α) (h_dist : Integrable (fun x => dist x a) μ) :
    Integrable f μ := by
  have h_majorant : Integrable (fun x => ‖f a‖ + (K : ℝ) * dist x a) μ :=
    (integrable_const ‖f a‖).add (h_dist.const_mul (K : ℝ))
  exact h_majorant.mono' hf.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (hf.norm_le_add_mul_dist a))

end LipschitzWith
