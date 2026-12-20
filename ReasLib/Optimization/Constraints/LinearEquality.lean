/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Feasible sets of linear equalities

The feasible set of a finite real equality system is the preimage of the
right-hand side vector `b` under multiplication by `Aᵀ`. Its membership
lemma expresses this directly as the coordinate equation `Aᵀ x = b`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 11.5.
-/

public section

noncomputable section

open Matrix

variable {ambientDim constraintDim : ℕ}

/-- The feasible set of the equality-constrained system `Aᵀ x = b`. -/
@[expose] def linearlyConstrainedFeasibleSet
    (A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (b : EuclideanSpace ℝ (Fin constraintDim)) : Set (EuclideanSpace ℝ (Fin ambientDim)) :=
  {x | Aᵀ *ᵥ WithLp.ofLp x = WithLp.ofLp b}

/-- Membership in `linearlyConstrainedFeasibleSet A b` is exactly the equation `Aᵀ x = b`. -/
theorem mem_linearlyConstrainedFeasibleSet_iff
    (A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (b : EuclideanSpace ℝ (Fin constraintDim)) (x : EuclideanSpace ℝ (Fin ambientDim)) :
    x ∈ linearlyConstrainedFeasibleSet A b ↔ Aᵀ *ᵥ WithLp.ofLp x = WithLp.ofLp b :=
  Iff.rfl
