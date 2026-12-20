/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.RectangularSVD
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import Mathlib.Tactic.Linarith

/-!
# Frobenius geometry of rectangular matrices

Orthogonal changes of the row and column bases preserve the Frobenius
norm. In fixed orthogonal bases, rectangular diagonal matrices have
Frobenius distance equal to the Euclidean distance between their diagonal
profiles. Taking the ordered singular values is nonexpansive from
Frobenius distance to Euclidean distance.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix

variable {m n : ℕ}

/-- The Frobenius norm is invariant under orthogonal changes of the row and column bases. -/
theorem frobenius_norm_orthogonal_transport
    (U : orthogonalGroup (Fin m) ℝ) (V : orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)‖ = ‖A‖ := by
  rw [frobenius_norm_right_mul_eq_of_mem_unitary V.property,
    frobenius_norm_mul_eq_of_mem_unitary (transpose_mem_orthogonalGroup _ U.property)]

/-- The Frobenius norm of a rectangular diagonal equals the Euclidean norm of its profile. -/
theorem frobenius_norm_rectangularDiagonal
    (x : Fin (min m n) → ℝ) :
    ‖rectangularDiagonal (m := m) (n := n) x‖ =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (min m n)))‖ := by
  rw [frobenius_norm_eq_sqrt_trace_transpose_mul, rectangularDiagonal_trace_sum_sq,
    euclideanSpace_norm_eq_sqrt_sum_sq]

/-- The Frobenius distance between rectangular diagonals equals the Euclidean distance
between their profiles. -/
theorem frobenius_norm_rectangularDiagonal_sub
    (x y : Fin (min m n) → ℝ) :
    ‖rectangularDiagonal (m := m) (n := n) x - rectangularDiagonal y‖ =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (min m n))) - WithLp.toLp 2 y‖ := by
  rw [← rectangularDiagonalLinearMap_apply x, ← rectangularDiagonalLinearMap_apply y,
    ← map_sub, rectangularDiagonalLinearMap_apply, ← WithLp.toLp_sub]
  exact frobenius_norm_rectangularDiagonal (x - y)

/-- A rectangular diagonal realization in fixed orthogonal bases preserves profile distance
from Euclidean to Frobenius geometry. -/
theorem orthogonalRectangularDiagonal_distance
    (U : orthogonalGroup (Fin m) ℝ) (V : orthogonalGroup (Fin n) ℝ)
    (x y : Fin (min m n) → ℝ) :
    ‖orthogonalRectangularDiagonal U V x - orthogonalRectangularDiagonal U V y‖ =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (min m n))) - WithLp.toLp 2 y‖ := by
  calc
    _ = ‖(U : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        (orthogonalRectangularDiagonal U V x - orthogonalRectangularDiagonal U V y) *
        (V : Matrix (Fin n) (Fin n) ℝ)‖ := (frobenius_norm_orthogonal_transport U V _).symm
    _ = ‖rectangularDiagonal (m := m) (n := n) x - rectangularDiagonal y‖ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, orthogonalRectangularDiagonal_cancel,
        orthogonalRectangularDiagonal_cancel]
    _ = _ := frobenius_norm_rectangularDiagonal_sub x y

/-- The Euclidean distance between ordered singular-value profiles is at most the
Frobenius distance between the corresponding real rectangular matrices. -/
lemma singularValueDistance_le_frobeniusDistance
    (W X : Matrix (Fin m) (Fin n) ℝ) :
    ‖(WithLp.toLp 2 (singular_value_function W) : EuclideanSpace ℝ (Fin (min m n))) -
      WithLp.toLp 2 (singular_value_function X)‖ ≤ ‖W - X‖ := by
  let σW : Fin (min m n) → ℝ := singular_value_function W
  let σX : Fin (min m n) → ℝ := singular_value_function X
  let wE : EuclideanSpace ℝ (Fin (min m n)) := WithLp.toLp (p := (2 : ENNReal)) σW
  let xE : EuclideanSpace ℝ (Fin (min m n)) := WithLp.toLp (p := (2 : ENNReal)) σX
  have hwE_inner : inner ℝ wE wE = dotProduct σW σW := by
    simpa only [wE] using! EuclideanSpace.inner_toLp_toLp σW σW
  have hσW_sq : ‖wE‖ ^ (2 : ℕ) = dotProduct σW σW := by
    calc
      ‖wE‖ ^ (2 : ℕ) = inner ℝ wE wE := by
            exact (real_inner_self_eq_norm_sq wE).symm
      _ = dotProduct σW σW := hwE_inner
  have hxE_inner : inner ℝ xE xE = dotProduct σX σX := by
    simpa only [xE] using! EuclideanSpace.inner_toLp_toLp σX σX
  have hσX_sq : ‖xE‖ ^ (2 : ℕ) = dotProduct σX σX := by
    calc
      ‖xE‖ ^ (2 : ℕ) = inner ℝ xE xE := by
            exact (real_inner_self_eq_norm_sq xE).symm
      _ = dotProduct σX σX := hxE_inner
  have hσ_inner : inner ℝ wE xE = dotProduct σW σX := by
    simpa [wE, xE, dotProduct_comm] using EuclideanSpace.inner_toLp_toLp σW σX
  have hleft :
      ‖wE - xE‖ ^ (2 : ℕ) =
        dotProduct σW σW - 2 * dotProduct σW σX + dotProduct σX σX := by
    rw [norm_sub_sq_real, hσW_sq, hσ_inner, hσX_sq]
  have hWX_inner : inner ℝ W X = Matrix.trace (Wᵀ * X) := by
    rw [real_inner_comm, inner_eq_trace_transpose_mul]
  have hright :
      ‖W - X‖ ^ (2 : ℕ) =
        Matrix.trace (Wᵀ * W) - 2 * Matrix.trace (Wᵀ * X) + Matrix.trace (Xᵀ * X) := by
    -- Rewrite the matrix norm squared through the Frobenius inner product.
    calc
      ‖W - X‖ ^ (2 : ℕ) = ‖W‖ ^ (2 : ℕ) - 2 * inner ℝ W X + ‖X‖ ^ (2 : ℕ) := by
            exact norm_sub_sq_real W X
      _ = Matrix.trace (Wᵀ * W) - 2 * Matrix.trace (Wᵀ * X) + Matrix.trace (Xᵀ * X) := by
            rw [hWX_inner, frobenius_norm_sq_eq_trace_transpose_mul,
              frobenius_norm_sq_eq_trace_transpose_mul]
  have hvn : Matrix.trace (Wᵀ * X) ≤ dotProduct σW σX := by
    simpa [σW, σX] using von_neumann_trace_inequality W X
  have htraceW : Matrix.trace (Wᵀ * W) = dotProduct σW σW := by
    simpa [σW] using trace_transpose_mul_eq_dotProduct_singular_value_function W
  have htraceX : Matrix.trace (Xᵀ * X) = dotProduct σX σX := by
    simpa [σX] using trace_transpose_mul_eq_dotProduct_singular_value_function X
  have hsq : ‖wE - xE‖ ^ 2 ≤ ‖W - X‖ ^ 2 := by
    rw [hleft, hright, htraceW, htraceX]
    linarith [hvn]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end Matrix

/-- Reconstruct a rectangular matrix from Euclidean coordinates `x` as
`U * Matrix.rectangularDiagonal x.ofLp * Vᵀ` in the prescribed orthogonal bases. -/
@[expose] noncomputable def orthogonalRectangularDiagonalMapEuclidean
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin (min m n)) → Matrix (Fin m) (Fin n) ℝ :=
  fun x ↦ Matrix.orthogonalRectangularDiagonal U V x.ofLp
