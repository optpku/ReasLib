/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Smooth exact penalty with a free multiplier

The penalty adds two terms to the Lagrangian. One is a multiple of the
squared equality-constraint residual. The other is a multiple of the
squared norm of the stationarity residual `g x - A x * λ` after applying
the matrix `M x`. The expansion lemma writes the multiplier pairing with
the constraint vector first.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.5.
-/

public section

namespace ReasLib.Optimization

variable {X : Type*} {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The smooth exact penalty with a free multiplier, a quadratic constraint penalty,
and the squared norm of the transformed stationarity residual. -/
noncomputable def smoothExactPenaltyFunction
    (f : X → ℝ) (c : X → EuclideanSpace ℝ ι) (g : X → EuclideanSpace ℝ κ)
    (A : X → Matrix κ ι ℝ) (M : X → Matrix τ κ ℝ)
    (σ ρ : ℝ) (x : X) (lam : EuclideanSpace ℝ ι) : ℝ :=
  f x - dotProduct lam (c x) + (1 / 2 : ℝ) * σ * ‖c x‖ ^ 2 +
    (1 / 2 : ℝ) * ρ * ‖(M x).mulVec (g x - (A x).mulVec lam)‖ ^ 2

/-- Expanding the penalty pairs the constraint residual with the multiplier. -/
theorem smoothExactPenaltyFunction_apply
    (f : X → ℝ) (c : X → EuclideanSpace ℝ ι) (g : X → EuclideanSpace ℝ κ)
    (A : X → Matrix κ ι ℝ) (M : X → Matrix τ κ ℝ)
    (σ ρ : ℝ) (x : X) (lam : EuclideanSpace ℝ ι) :
    smoothExactPenaltyFunction f c g A M σ ρ x lam =
      f x - dotProduct (c x) lam + (1 / 2 : ℝ) * σ * ‖c x‖ ^ 2 +
        (1 / 2 : ℝ) * ρ * ‖(M x).mulVec (g x - (A x).mulVec lam)‖ ^ 2 := by
  rw [smoothExactPenaltyFunction, dotProduct_comm lam (c x)]

end ReasLib.Optimization
