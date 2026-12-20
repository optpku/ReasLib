/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Assignment
public import ReasLib.Optimization.IntegerProgramming.Permutahedron

/-!
# The assignment projection for the permutahedron

Multiplying an assignment matrix by the ascending value vector gives a linear
map whose coordinates are weighted row sums. On a permutation matrix, the map
returns the corresponding permutation of the ascending vector. These vectors
are the generators of the permutahedron.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 4.
-/

open scoped BigOperators

public section

namespace AssignmentPermutahedron

/-- The linear projection sending an assignment matrix to the vector of weighted row sums
for the ascending value vector. -/
def assignmentProjection (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
  (LinearMap.applyₗ (ascending_vector n)).comp Matrix.toLin'.toLinearMap

/-- Applying the assignment projection computes each coordinate as the weighted sum of its row. -/
theorem assignmentProjection_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    assignmentProjection n M = fun i ↦ ∑ j : Fin n, ascending_vector n j * M i j := by
  ext i
  simp [assignmentProjection, Matrix.toLin'_apply', Matrix.mulVec, dotProduct, mul_comm]

/-- The assignment projection sends a permutation matrix to the correspondingly permuted
ascending value vector. -/
theorem assignmentProjection_permMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    assignmentProjection n (σ.permMatrix ℝ) = ascending_vector n ∘ σ := by
  have hmul : Matrix.mulVec (σ.permMatrix ℝ) (ascending_vector n) = ascending_vector n ∘ σ :=
    Matrix.permMatrix_mulVec σ
  ext i
  rw [assignmentProjection_apply]
  simpa [Matrix.mulVec, dotProduct, mul_comm] using
    congrArg (fun v : Fin n → ℝ ↦ v i) hmul

end AssignmentPermutahedron
