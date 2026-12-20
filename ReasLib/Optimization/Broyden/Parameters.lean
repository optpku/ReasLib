/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Parameters for the inverse and Hessian Broyden updates

The conversion from the inverse-form parameter to the Hessian-form
parameter uses the product of the inverse and Hessian quadratic
forms on the secant pair, divided by the squared curvature pairing.
Writing this scalar as `μ`, the conversion denominator
`φ - 1 - φ * μ` vanishes exactly at `φ = 1 / (1 - μ)` when `μ ≠ 1`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

noncomputable section

namespace Broyden

variable {ι : Type*} [Fintype ι]

/-- The scalar `μ = (yᵀ H y) * (sᵀ B s) / (sᵀ y)^2` in the relation between
the inverse and Hessian forms of the Broyden family. -/
@[expose] def mu (H B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) : ℝ :=
  dotProduct y (H.mulVec y) * dotProduct s (B.mulVec s) / (dotProduct s y) ^ 2

/-- The Broyden scalar is the product of the quadratic forms of `H` at `y`
and `B` at `s`, divided by the square of the dot product of `s` and `y`. -/
@[simp] theorem mu_eq (H B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    mu H B s y =
      dotProduct y (H.mulVec y) * dotProduct s (B.mulVec s) / (dotProduct s y) ^ 2 := rfl

/-- The Hessian-form Broyden parameter corresponding to the inverse-form parameter `φ`
is `(φ - 1) / (φ - 1 - φ * μ)`, where `μ = mu H B s y`. -/
@[expose] def theta (H B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) (φ : ℝ) : ℝ :=
  (φ - 1) / (φ - 1 - φ * mu H B s y)

/-- The Hessian-form Broyden parameter expands as
`θ = (φ - 1) / (φ - 1 - φ * μ)` in terms of the inverse-form parameter `φ` and `μ`. -/
theorem theta_eq (H B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) (φ : ℝ) :
    theta H B s y φ = (φ - 1) / (φ - 1 - φ * mu H B s y) := rfl

/-- The denominator converting the inverse-form parameter to the Hessian-form
parameter vanishes exactly at the degenerate Broyden parameter. -/
theorem theta_denominator_eq_zero_iff (H B : Matrix ι ι ℝ)
    (s y : EuclideanSpace ℝ ι) (φ : ℝ) (hμ : 1 - mu H B s y ≠ 0) :
    φ - 1 - φ * mu H B s y = 0 ↔ φ = 1 / (1 - mu H B s y) := by
  rw [eq_div_iff hμ]
  constructor <;> intro h <;> linarith only [h]

end Broyden
