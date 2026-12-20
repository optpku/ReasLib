/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A quartic objective from a quadratic form

For a real matrix `A` on a finite Euclidean space and a scalar `σ`,
`Optimization.quarticObjective` is half the squared Euclidean norm plus
`σ / 4` times the square of the quadratic form `⟪x, A x⟫`. The evaluation
lemma expresses the form using the Euclidean linear map of the matrix.
-/

public section

noncomputable section

namespace Optimization

/-- The quartic objective consisting of half the squared Euclidean norm plus `σ / 4` times
the square of the quadratic form `xᵀ A x` for a real matrix `A`. -/
@[expose] def quarticObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (σ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) +
    (σ / 4) * (inner ℝ x (A.toEuclideanLin x)) ^ (2 : ℕ)

/-- The quartic objective evaluates using the real inner product of `x` with `A x`
as its quadratic form. -/
theorem quarticObjective_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    quarticObjective A σ x =
      (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) +
        (σ / 4) * (inner ℝ x (A.toEuclideanLin x)) ^ (2 : ℕ) := rfl

end Optimization
