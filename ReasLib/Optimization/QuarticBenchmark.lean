module

public import ReasLib.Optimization.QuarticObjective
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

public section

noncomputable section

namespace QuarticBenchmark

/-- The symmetric coefficient matrix of the four-dimensional quartic Newton benchmark. -/
@[expose] def matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(5 : ℝ), 1, 0, 1 / 2;
    1, 4, 1 / 2, 0;
    0, 1 / 2, 3, 0;
    1 / 2, 0, 0, 2]

/-- The quadratic form `xᵀ A x` associated to the benchmark matrix `A`. -/
@[expose] def quadraticForm (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  inner ℝ x (matrix.toEuclideanLin x)

/-- The four-dimensional quartic Newton benchmark objective
`f(x) = 1 / 2 * ‖x‖^2 + σ / 4 * (xᵀ A x)^2`, where `A` is the benchmark matrix and
`xᵀ A x` is its quadratic form. -/
@[expose] def objective (σ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Optimization.quarticObjective matrix σ x

/-- The benchmark objective evaluates to half the squared Euclidean norm plus `σ / 4`
times the squared benchmark quadratic form. -/
theorem objective_apply (σ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    objective σ x =
      (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) +
        (σ / 4) * (quadraticForm x) ^ (2 : ℕ) := rfl

/-- The benchmark weight `σ = 1`. -/
@[expose] def sigmaOne : ℝ :=
  1

/-- The benchmark weight `σ = 10^4`. -/
@[expose] def sigmaTenThousand : ℝ :=
  (10 : ℝ) ^ (4 : ℕ)

/-- The initial point `(cos 70°, sin 70°, cos 70°, sin 70°)`. -/
@[expose] def initialPoint70 : EuclideanSpace ℝ (Fin 4) :=
  let r : ℝ := (70 : ℝ) * Real.pi / 180
  !₂[Real.cos r, Real.sin r, Real.cos r, Real.sin r]

/-- The initial point `(cos 50°, sin 50°, cos 50°, sin 50°)`. -/
@[expose] def initialPoint50 : EuclideanSpace ℝ (Fin 4) :=
  let r : ℝ := (50 : ℝ) * Real.pi / 180
  !₂[Real.cos r, Real.sin r, Real.cos r, Real.sin r]

end QuarticBenchmark
