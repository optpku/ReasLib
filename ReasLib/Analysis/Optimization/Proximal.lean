/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Affine
public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Existence
public import ReasLib.Optimization.Proximal.Indicator
public import ReasLib.Optimization.Proximal.Moreau
public import ReasLib.Optimization.Proximal.NonconvexEReal
public import ReasLib.Optimization.Proximal.Nonexpansive
public import ReasLib.Optimization.Proximal.Operators.HardThresholding
public import ReasLib.Optimization.Proximal.Operators.SoftThresholding
public import ReasLib.Optimization.Proximal.Optimality
public import ReasLib.Optimization.Proximal.Quadratic
public import ReasLib.Optimization.Proximal.Radial
public import ReasLib.Optimization.Proximal.RealValued.Basic
public import ReasLib.Optimization.Proximal.RealValued.Existence
public import ReasLib.Optimization.Proximal.RealValued.Nonconvex
public import ReasLib.Optimization.Proximal.RealValued.Optimality
public import ReasLib.Optimization.Proximal.Scalar.AbsoluteValue
public import ReasLib.Optimization.Proximal.Scalar.Cubic
public import ReasLib.Optimization.Proximal.Scalar.Linear
public import ReasLib.Optimization.Proximal.Scalar.LogBarrier
public import ReasLib.Optimization.Proximal.Separable
public import ReasLib.Analysis.InnerProductSpace.MetricProjection

/-!
# Proximal mappings and metric projection

This module collects the proximal mapping API, including existence and optimality
results, Moreau identities, nonexpansiveness, and formulas for common penalties.
In a real Hilbert space, the proximal mapping of the extended indicator of a
nonempty closed convex set is the singleton containing the metric projection.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
-/

@[expose] public section
noncomputable section
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a nonempty closed convex set in a complete real inner product space, the proximal
mapping of its extended indicator is the singleton containing its metric projection. -/
public theorem prox_extendedIndicator_eq_singleton_metricProjection
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (x : E) :
    prox[extendedIndicator C] x = {projectionPoint C hC_nonempty hC_closed hC_convex x} := by
  rw [prox_extendedIndicator_eq_projection_mapping C hC_nonempty x]
  exact (projection_mapping_eq_singleton_iff_inner_le_zero C hC_convex x
    (projectionPoint_mem C hC_nonempty hC_closed hC_convex x)).2
      (inner_sub_metricProjection_le_zero C hC_nonempty hC_closed hC_convex x)

end
