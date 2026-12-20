/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup

/-!
# Orthogonal diagonal sign matrices

`Matrix.signDiagonalOrthogonal` forms a real orthogonal matrix from the signs of a vector's
coordinates, taking the sign of zero to be positive. Multiplying by this matrix acts on each
coordinate independently by the corresponding sign.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal matrix of the coordinatewise sign pattern is orthogonal. -/
noncomputable def signDiagonalOrthogonal (x : ι → ℝ) : Matrix.orthogonalGroup ι ℝ :=
  diagonalOrthogonalOfSqEqOne (sign_pattern x) fun i ↦ by
    calc
      sign_pattern x i * sign_pattern x i = |sign_pattern x i| ^ 2 := by
        rw [sq_abs, pow_two]
      _ = 1 := by rw [abs_sign_pattern, one_pow]

/-- The underlying matrix of the orthogonal sign action is diagonal with the given sign pattern. -/
@[simp] theorem signDiagonalOrthogonal_coe (x : ι → ℝ) :
    (signDiagonalOrthogonal x : Matrix ι ι ℝ) = Matrix.diagonal (sign_pattern x) :=
  diagonalOrthogonalOfSqEqOne_coe _ _

/-- The orthogonal sign matrix acts by coordinatewise multiplication. -/
theorem signDiagonalOrthogonal_mulVec (x z : ι → ℝ) :
    (signDiagonalOrthogonal x : Matrix ι ι ℝ).mulVec z =
      fun i ↦ sign_pattern x i * z i := by
  ext i
  simp [Matrix.mulVec_diagonal]

end Matrix
