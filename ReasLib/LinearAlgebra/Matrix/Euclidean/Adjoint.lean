/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.Euclidean

/-!
# Transpose and adjoint for real Euclidean matrix actions

The transpose moves a real matrix action across the Euclidean inner product.
This rewrites the pairing of a multiplier with the affine residual `Aᵀ x - b`
as the pairing of `x` with the matrix applied to the multiplier, minus the
pairing of `b` with the multiplier. The module also shows that a vector
orthogonal to the kernel of a matrix action lies in the range of the transpose
action.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006).
-/

@[expose] public section

noncomputable section

namespace Matrix

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin m)
local notation "Multiplier" => EuclideanSpace ℝ (Fin m)
local notation "ConstraintMatrix" => Matrix (Fin n) (Fin m) ℝ

/-- Pairing against `A λ` is the same as pairing `Aᵀ x`
against `λ`. -/
lemma inner_matrix_action_eq_inner_transpose_action
    (A : ConstraintMatrix) (x : Point) (multiplier : Multiplier) :
    inner ℝ x (Matrix.toEuclideanLin A multiplier) =
      inner ℝ (Matrix.toEuclideanLin A.transpose x) multiplier := by
  have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A.transpose) = Matrix.toEuclideanLin A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A.transpose)).symm
  -- Rewrite the right-hand side through the adjoint of `x ↦ Aᵀ x`.
  calc
    inner ℝ x (Matrix.toEuclideanLin A multiplier)
        = inner ℝ x ((Matrix.toEuclideanLin A.transpose).adjoint multiplier) := by
            rw [hadj]
    _ = inner ℝ (Matrix.toEuclideanLin A.transpose x) multiplier := by
          simpa using
            (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A.transpose) x multiplier)

/-- The affine constraint sum is
the linear pairing with `A λ` minus the constant term `⟪b, λ⟫`. -/
lemma transpose_constraint_sum_eq_inner
    (A : ConstraintMatrix) (b : ConstraintPoint) (x : Point) (multiplier : Multiplier) :
    (∑ i : Fin m, multiplier i * ((A.transpose.mulVec x - b) i)) =
      inner ℝ x (Matrix.toEuclideanLin A multiplier) - inner ℝ b multiplier := by
  have hmain :
      inner ℝ x (Matrix.toEuclideanLin A multiplier) =
        inner ℝ (Matrix.toEuclideanLin A.transpose x) multiplier :=
    inner_matrix_action_eq_inner_transpose_action A x multiplier
  -- First compress the coordinate sum into a single inner product on the constraint space.
  calc
    (∑ i : Fin m, multiplier i * ((A.transpose.mulVec x - b) i))
        = inner ℝ (Matrix.toEuclideanLin A.transpose x - b) multiplier := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, Matrix.mulVec]
    _ = inner ℝ (Matrix.toEuclideanLin A.transpose x) multiplier - inner ℝ b multiplier := by
          rw [inner_sub_left]
    _ = inner ℝ x (Matrix.toEuclideanLin A multiplier) - inner ℝ b multiplier := by
          rw [← hmain]

/-- Orthogonality to the kernel of the Euclidean matrix action
forces membership in the range of the transpose action. -/
lemma exists_in_range_transpose_of_orthogonal_ker
    {rows cols : ℕ}
    (A : Matrix (Fin rows) (Fin cols) ℝ) (g : EuclideanSpace ℝ (Fin cols))
    (hg : ∀ d : EuclideanSpace ℝ (Fin cols),
      Matrix.toEuclideanLin A d = 0 → inner ℝ d g = 0) :
    ∃ multiplier : EuclideanSpace ℝ (Fin rows),
      Matrix.toEuclideanLin A.transpose multiplier = g := by
  let T : EuclideanSpace ℝ (Fin cols) →ₗ[ℝ] EuclideanSpace ℝ (Fin rows) := Matrix.toEuclideanLin A
  have hgOrth : g ∈ T.kerᗮ := by
    rw [Submodule.mem_orthogonal']
    intro d hd
    -- Convert kernel membership back to the matrix equation used by the affine-feasible route.
    simpa [real_inner_comm] using hg d (by simpa [T] using hd)
  rw [LinearMap.orthogonal_ker] at hgOrth
  have hadj : LinearMap.adjoint T = Matrix.toEuclideanLin A.transpose := by
    dsimp [T]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A)).symm
  rcases hgOrth with ⟨multiplier, hmultiplier⟩
  refine ⟨multiplier, ?_⟩
  simpa [hadj] using hmultiplier

end Matrix
