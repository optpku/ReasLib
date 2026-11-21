module

public import Mathlib.Analysis.InnerProductSpace.PiL2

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
