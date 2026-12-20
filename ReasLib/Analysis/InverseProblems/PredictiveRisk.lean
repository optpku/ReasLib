/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.UnitaryGroup
import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# Discrete predictive risk

Predictive risk is the squared Euclidean norm of a prediction error divided
by the number of observations. It is unchanged by orthogonal changes of
coordinates and scales quadratically under scalar multiplication. After a
diagonal matrix acts on the error, the risk is the average of the squared
error coordinates weighted by the squared diagonal entries.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

@[expose] public section

noncomputable section

universe u

section PredictiveRisk

variable {n : Type u} [Fintype n]

/-- The predictive risk is the normalized squared Euclidean norm of a predictive error vector. -/
def predictiveRisk (p : EuclideanSpace ℝ n) : ℝ :=
  ‖p‖ ^ 2 / (Fintype.card n : ℝ)

/-- The defining formula for `predictiveRisk`. -/
@[simp] theorem predictiveRisk_def (p : EuclideanSpace ℝ n) :
    predictiveRisk p = ‖p‖ ^ 2 / (Fintype.card n : ℝ) := by
  simp [predictiveRisk]

/-- Scaling a discrete vector scales its predictive risk by the square of that
factor. -/
theorem predictiveRisk_smul (s : ℝ) (p : EuclideanSpace ℝ n) :
    predictiveRisk (s • p) = s ^ 2 * predictiveRisk p := by
  rw [predictiveRisk_def, predictiveRisk_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]

end PredictiveRisk

section MatrixAction

open scoped BigOperators

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The predictive risk of a Euclidean vector is invariant under an orthogonal
matrix acting on the vector. -/
theorem predictiveRisk_toEuclideanLin_eq_of_orthogonal
    (U : Matrix n n ℝ) (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n) :
    predictiveRisk (U.toEuclideanLin x) = predictiveRisk x := by
  rw [predictiveRisk_def, predictiveRisk_def,
    Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal U hU x]

/-- The predictive risk after applying a diagonal matrix to a Euclidean vector is
the sum of the squared coordinates weighted by the squared diagonal entries,
divided by the number of coordinates. -/
theorem predictiveRisk_diagonal_eq_sum
    (c : n → ℝ) (ξ : EuclideanSpace ℝ n) :
    predictiveRisk (Matrix.toEuclideanLin (Matrix.diagonal c) ξ) =
      (∑ i : n, (c i) ^ 2 * (ξ i) ^ 2) / (Fintype.card n : ℝ) := by
  rw [predictiveRisk_def, Matrix.toEuclideanLin_diagonal_norm_sq]

end MatrixAction

end
