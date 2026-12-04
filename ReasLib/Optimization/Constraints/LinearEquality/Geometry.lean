/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Constraints.LinearEquality
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Geometry of linear equality constraints

The feasible set defined by `Aᵀ x = b` is the preimage of a singleton under a continuous
linear map on Euclidean space. This description gives closedness and hence completeness,
and also proves convexity.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 11.
-/

@[expose] public section

noncomputable section

open Matrix

variable {n m : ℕ}

local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin m)
local notation "ConstraintMatrix" => Matrix (Fin n) (Fin m) ℝ

private theorem linearlyConstrainedFeasibleSet_eq_preimage
    (A : ConstraintMatrix) (b : ConstraintPoint) :
    linearlyConstrainedFeasibleSet A b = (Matrix.toEuclideanLin A.transpose) ⁻¹' {b} := by
  ext x
  constructor
  · intro hx
    exact congrArg (WithLp.toLp 2) hx
  · intro hx
    exact congrArg WithLp.ofLp hx

/-- The linearly equality-constrained feasible set `linearlyConstrainedFeasibleSet A b` is
complete. -/
theorem isComplete_linearlyConstrainedFeasibleSet
    (A : ConstraintMatrix) (b : ConstraintPoint) :
    IsComplete (linearlyConstrainedFeasibleSet A b) := by
  rw [linearlyConstrainedFeasibleSet_eq_preimage]
  exact (isClosed_singleton.preimage
    (Matrix.toEuclideanLin A.transpose).continuous_of_finiteDimensional).isComplete

/-- The linearly equality-constrained feasible set `linearlyConstrainedFeasibleSet A b` is
convex. -/
theorem convex_linearlyConstrainedFeasibleSet
    (A : ConstraintMatrix) (b : ConstraintPoint) :
    Convex ℝ (linearlyConstrainedFeasibleSet A b) := by
  rw [linearlyConstrainedFeasibleSet_eq_preimage]
  exact (convex_singleton b).linear_preimage _
