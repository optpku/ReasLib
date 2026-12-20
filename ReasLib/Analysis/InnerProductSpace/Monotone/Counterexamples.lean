/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Euclidean.Plane.Rotation
public import ReasLib.Analysis.InnerProductSpace.Monotone.Adjoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Products of monotone operators on the Euclidean plane

The all-ones matrix and the first-coordinate projection are monotone
because their quadratic forms are `(x₀ + x₁)²` and `x₀²`. Their product
has a negative quadratic form at `(1, -2)`. Both quarter-turn rotations
have zero quadratic form, while squaring a quarter-turn gives minus the
identity, whose quadratic form is negative on every nonzero vector.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 20.
-/

public section

noncomputable section

open scoped EuclideanSpace InnerProductSpace Matrix

namespace EuclideanPlane

/-- The two-by-two matrix whose entries are all one. -/
private def allOnesMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

/-- The two-by-two diagonal matrix with diagonal entries one and zero. -/
private def firstCoordinateProjectorMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

private theorem allOnesMatrix_transpose : allOnesMatrix.transpose = allOnesMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [allOnesMatrix]

private theorem firstCoordinateProjectorMatrix_transpose :
    firstCoordinateProjectorMatrix.transpose = firstCoordinateProjectorMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [firstCoordinateProjectorMatrix]

/-- The bounded endomorphism of the Euclidean plane induced by `[[1, 1], [1, 1]]`. -/
@[expose] def allOnesOperator :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) !![1, 1; 1, 1]

/-- The bounded orthogonal projection onto the first coordinate axis of the Euclidean plane,
induced by `[[1, 0], [0, 0]]`. -/
@[expose] def firstCoordinateProjector :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) !![1, 0; 0, 0]

private theorem allOnesOperator_isPositive : allOnesOperator.IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff' _).2 ⟨?_, ?_⟩
  · change IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) allOnesMatrix)
    rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, allOnesMatrix_transpose]
  · intro x
    change 0 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) allOnesMatrix x, x⟫_ℝ
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
    have hquad : x ⬝ᵥ allOnesMatrix *ᵥ x = (x 0 + x 1) ^ 2 := by
      simp [allOnesMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hquad]
    exact sq_nonneg _

private theorem firstCoordinateProjector_isPositive : firstCoordinateProjector.IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff' _).2 ⟨?_, ?_⟩
  · change IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) firstCoordinateProjectorMatrix)
    rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, firstCoordinateProjectorMatrix_transpose]
  · intro x
    change 0 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) firstCoordinateProjectorMatrix x, x⟫_ℝ
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
    simpa [firstCoordinateProjectorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two]
      using sq_nonneg (x 0)

private theorem neg_quarterTurnOperator_adjoint_eq_neg :
    (-quarterTurnOperator).adjoint = -(-quarterTurnOperator) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_neg,
    ContinuousLinearMap.star_eq_adjoint, quarterTurnOperator_adjoint_eq_neg]

/-- The all-ones operator is monotone on the Euclidean plane. Its diagonal quadratic form
at `(x₀, x₁)` is `(x₀ + x₁)²`. -/
theorem allOnesOperator_isMonotone : allOnesOperator.toLinearMap.IsMonotone := by
  exact allOnesOperator_isPositive.toLinearMap.isMonotone

/-- The first-coordinate projection is monotone on the Euclidean plane. Its diagonal quadratic
form at `(x₀, x₁)` is `x₀²`. -/
theorem firstCoordinateProjector_isMonotone :
    firstCoordinateProjector.toLinearMap.IsMonotone := by
  exact firstCoordinateProjector_isPositive.toLinearMap.isMonotone

/-- The counterclockwise quarter-turn is monotone on the Euclidean plane because its
diagonal quadratic form vanishes. -/
theorem quarterTurnOperator_isMonotone : quarterTurnOperator.toLinearMap.IsMonotone := by
  exact ContinuousLinearMap.isMonotone_of_adjoint_eq_neg
    quarterTurnOperator quarterTurnOperator_adjoint_eq_neg

/-- The clockwise quarter-turn is monotone on the Euclidean plane because its
diagonal quadratic form vanishes. -/
theorem neg_quarterTurnOperator_isMonotone :
    (-quarterTurnOperator).toLinearMap.IsMonotone := by
  exact ContinuousLinearMap.isMonotone_of_adjoint_eq_neg
    (-quarterTurnOperator) neg_quarterTurnOperator_adjoint_eq_neg

/-- Applying the all-ones operator after the first-coordinate projection gives a nonmonotone
operator. The resulting matrix is `[[1, 0], [1, 0]]`, whose diagonal quadratic form at
`(1, -2)` is `-1`. -/
theorem allOnesOperator_mul_firstCoordinateProjector_not_isMonotone :
    ¬ (allOnesOperator * firstCoordinateProjector).toLinearMap.IsMonotone := by
  intro h
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, -2]
  have hx := h x
  change 0 ≤ ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) allOnesMatrix *
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) firstCoordinateProjectorMatrix) x, x⟫_ℝ at hx
  rw [← map_mul, real_inner_comm, Matrix.inner_toEuclideanCLM] at hx
  norm_num [x, allOnesMatrix, firstCoordinateProjectorMatrix, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_two] at hx

/-- The square of the quarter-turn is nonmonotone. It is the negative identity, whose
diagonal quadratic form is `-‖x‖²` and is negative at every nonzero vector. -/
theorem quarterTurnOperator_sq_not_isMonotone :
    ¬ (quarterTurnOperator ^ 2).toLinearMap.IsMonotone := by
  rw [quarterTurnOperator_sq]
  intro h
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hx := h x
  change 0 ≤ ⟪-x, x⟫_ℝ at hx
  rw [inner_neg_left, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply] at hx
  norm_num [x] at hx

end EuclideanPlane
