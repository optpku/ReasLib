/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ReasLib.Optimization.QuasiNewton
import Mathlib.Order.Filter.Extr
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Newton step for a supplied matrix field

The model adds the linear gradient term and the quadratic form of the
supplied matrix to the objective value at the base point. An invertible
matrix gives a unique Newton direction by applying its negative inverse
to the gradient. With a positive-definite matrix, this direction uniquely
minimizes the model and is a descent direction when the gradient is
nonzero. The full update adds the direction to the base point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 3
-/

public section

noncomputable section

open scoped Gradient

namespace Newton

variable {n : ℕ}

/-- The quadratic model at `xk` in the displacement `s`
is `f(xk) + ⟪∇ f xk, s⟫ + (1 / 2) ⟪s, (G xk) s⟫`, using the supplied matrix field `G`. -/
@[expose] def matrixQuadraticModel (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f xk + inner ℝ (∇ f xk) s +
    (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin (G xk) s)

/-- Evaluating the Newton quadratic model at the zero step returns `f(x_k)`. -/
theorem matrixQuadraticModel_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    matrixQuadraticModel f xk G 0 = f xk := by
  simp [matrixQuadraticModel]

/-- A displacement is a Newton direction for the supplied matrix field at `xk`
when `G xk` is invertible and sends its coordinates to the negative gradient coordinates. -/
@[expose] def IsMatrixDirectionAt (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsUnit (G xk) ∧ (G xk).mulVec s.ofLp = -(∇ f xk).ofLp

/-- A Newton direction is characterized by invertibility of the supplied matrix
and the Newton equation in coordinates. -/
theorem isMatrixDirectionAt_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    IsMatrixDirectionAt f xk G s ↔
      IsUnit (G xk) ∧ (G xk).mulVec s.ofLp = -(∇ f xk).ofLp := Iff.rfl

/-- The inverse-form Newton direction applies the negative inverse of the supplied matrix
at the base point to the gradient. -/
@[expose] def matrixDirection (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  BFGS.searchDirection (G xk) (∇ f xk)

/-- The inverse-form Newton direction is the negated Euclidean action of the inverse
supplied matrix on the gradient. -/
theorem matrixDirection_eq_neg_inv_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    matrixDirection f xk G =
      -(Matrix.toEuclideanLin ((G xk)⁻¹) (∇ f xk)) := by
  unfold matrixDirection
  rw [BFGS.searchDirection_def]
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change -((G xk)⁻¹).mulVec (∇ f xk).ofLp =
    (-(Matrix.toEuclideanLin ((G xk)⁻¹) (∇ f xk))).ofLp
  rw [WithLp.ofLp_neg, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

/-- For an invertible supplied matrix, the coordinates of the Newton direction
are the negative inverse-matrix-vector product with the gradient coordinates. -/
theorem ofLp_matrixDirection
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (_hGk : IsUnit (G xk)) :
    (matrixDirection f xk G).ofLp =
      -((G xk)⁻¹).mulVec (∇ f xk).ofLp := by
  rw [matrixDirection_eq_neg_inv_apply, WithLp.ofLp_neg, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

/-- If the supplied matrix is invertible at the base point, it sends the inverse-form
Newton direction to the negative gradient in coordinates. -/
theorem matrixDirection_mulVec
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (hGk : IsUnit (G xk)) :
    (G xk).mulVec (matrixDirection f xk G).ofLp = -(∇ f xk).ofLp := by
  have hdet : IsUnit (G xk).det := (Matrix.isUnit_iff_isUnit_det (G xk)).mp hGk
  rw [ofLp_matrixDirection f xk G hGk, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (G xk) hdet, Matrix.one_mulVec]

/-- At a point with an invertible supplied matrix, the inverse-form Newton direction
satisfies the Newton direction predicate. -/
theorem matrixDirection_isMatrixDirectionAt
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (hGk : IsUnit (G xk)) :
    IsMatrixDirectionAt f xk G (matrixDirection f xk G) := by
  exact ⟨hGk, matrixDirection_mulVec f xk G hGk⟩

/-- For an invertible supplied matrix, the inverse-matrix formula gives the unique
solution of the Newton linear system. -/
theorem isMatrixDirectionAt_iff_eq_matrixDirection
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hGk : IsUnit (G xk)) (s : EuclideanSpace ℝ (Fin n)) :
    IsMatrixDirectionAt f xk G s ↔ s = matrixDirection f xk G := by
  constructor
  · intro hs
    apply WithLp.ofLp_injective
    apply Matrix.mulVec_injective_of_isUnit hGk
    rw [hs.2, matrixDirection_mulVec f xk G hGk]
  · rintro rfl
    exact matrixDirection_isMatrixDirectionAt f xk G hGk

/-- For a positive-definite supplied matrix, the Newton quadratic model equals
its value at the inverse-form direction plus the quadratic curvature term in the displacement
from that direction. -/
lemma matrixQuadraticModel_eq_at_direction_add_curvature
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hGk : (G xk).PosDef) (s : EuclideanSpace ℝ (Fin n)) :
    matrixQuadraticModel f xk G s =
      matrixQuadraticModel f xk G (matrixDirection f xk G) +
        (1 / 2 : ℝ) * inner ℝ (s - matrixDirection f xk G)
          (Matrix.toEuclideanLin (G xk) (s - matrixDirection f xk G)) := by
  let g : EuclideanSpace ℝ (Fin n) := ∇ f xk
  let sN : EuclideanSpace ℝ (Fin n) := matrixDirection f xk G
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin (G xk)
  let d : EuclideanSpace ℝ (Fin n) := s - sN
  have hA_symm : A.IsSymmetric := by
    intro u v
    have htranspose : (G xk).transpose = G xk := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hGk.1.eq
    simpa only [A, htranspose] using
      (Matrix.inner_toEuclideanLin_eq_inner_transpose (G xk) u v)
  have hsN : A sN = -g := by
    apply WithLp.ofLp_injective
    simpa only [A, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, g, sN, WithLp.ofLp_neg] using
      matrixDirection_mulVec f xk G hGk.isUnit
  have hs : s = sN + d := by
    simp [d, sN, sub_eq_add_neg, add_left_comm]
  have hCrossLeft : inner ℝ sN (A d) = -inner ℝ g d := by
    calc
      inner ℝ sN (A d) = inner ℝ (A sN) d := by
        simpa [A] using (hA_symm sN d).symm
      _ = inner ℝ (-g) d := by rw [hsN]
      _ = -inner ℝ g d := by simp
  have hCrossRight : inner ℝ d (A sN) = -inner ℝ g d := by
    calc
      inner ℝ d (A sN) = inner ℝ d (-g) := by rw [hsN]
      _ = -inner ℝ d g := by simp
      _ = -inner ℝ g d := by rw [real_inner_comm]
  -- Expand the quadratic model around `sN` and cancel the mixed terms using the Newton equation.
  calc
    matrixQuadraticModel f xk G s
        = f xk + inner ℝ g (sN + d) +
            (1 / 2 : ℝ) * inner ℝ (sN + d) (A (sN + d)) := by
          rw [hs, matrixQuadraticModel]
    _ = f xk + inner ℝ g sN + inner ℝ g d +
          (1 / 2 : ℝ) * inner ℝ (sN + d) (A sN + A d) := by
          rw [inner_add_right, map_add]
          ring
    _ = f xk + inner ℝ g sN + inner ℝ g d +
          (1 / 2 : ℝ) *
            (inner ℝ sN (A sN) + inner ℝ sN (A d) +
              inner ℝ d (A sN) + inner ℝ d (A d)) := by
          simp [inner_add_left, inner_add_right]
          ring
    _ = f xk + inner ℝ g sN + (1 / 2 : ℝ) * inner ℝ sN (A sN) +
          (1 / 2 : ℝ) * inner ℝ d (A d) := by
          rw [hCrossLeft, hCrossRight]
          ring
    _ = matrixQuadraticModel f xk G sN +
          (1 / 2 : ℝ) * inner ℝ d (A d) := by
          simp [matrixQuadraticModel, g, sN, A]
    _ = matrixQuadraticModel f xk G (matrixDirection f xk G) +
          (1 / 2 : ℝ) * inner ℝ (s - matrixDirection f xk G)
            (Matrix.toEuclideanLin (G xk) (s - matrixDirection f xk G)) := by
          simp [sN, A, d]

/-- Under positive definiteness, minimizing the Newton quadratic model is equivalent to solving
the Newton linear system. -/
theorem isMinOn_matrixQuadraticModel_iff_isMatrixDirectionAt
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hGk : (G xk).PosDef)
    (s : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (matrixQuadraticModel f xk G) Set.univ s ↔
      IsMatrixDirectionAt f xk G s := by
  rw [isMatrixDirectionAt_iff_eq_matrixDirection f xk G hGk.isUnit s]
  let sN : EuclideanSpace ℝ (Fin n) := matrixDirection f xk G
  constructor
  · intro hsMin
    -- A global minimizer must make the positive-definite remainder vanish, hence equal `sN`.
    by_contra hs_ne
    have hs_le :
        matrixQuadraticModel f xk G s ≤ matrixQuadraticModel f xk G sN :=
      (isMinOn_univ_iff.mp hsMin) sN
    have hdiff_ne : (s - sN).ofLp ≠ 0 := by
      intro hzero
      apply hs_ne
      apply sub_eq_zero.mp
      apply WithLp.ofLp_injective
      simpa only [WithLp.ofLp_zero] using hzero
    have hcurv_pos :
        0 < inner ℝ (s - sN) (Matrix.toEuclideanLin (G xk) (s - sN)) := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
      exact hGk.dotProduct_mulVec_pos hdiff_ne
    have hstrict :
        matrixQuadraticModel f xk G sN < matrixQuadraticModel f xk G s := by
      have hhalf_pos :
          0 < (1 / 2 : ℝ) * inner ℝ (s - sN) (Matrix.toEuclideanLin (G xk) (s - sN)) := by
        nlinarith
      linarith [matrixQuadraticModel_eq_at_direction_add_curvature f xk G hGk s]
    exact (not_lt_of_ge hs_le) hstrict
  · intro hs_eq
    subst s
    rw [isMinOn_univ_iff]
    intro y
    -- The remainder term is nonnegative by positive semidefiniteness of the supplied matrix.
    have hcurv_nonneg :
        0 ≤ inner ℝ (y - sN) (Matrix.toEuclideanLin (G xk) (y - sN)) := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
      exact hGk.posSemidef.dotProduct_mulVec_nonneg (y - sN).ofLp
    have hhalf_nonneg :
        0 ≤ (1 / 2 : ℝ) * inner ℝ (y - sN) (Matrix.toEuclideanLin (G xk) (y - sN)) := by
      nlinarith
    linarith [matrixQuadraticModel_eq_at_direction_add_curvature f xk G hGk y]

/-- For a positive-definite supplied matrix, a displacement minimizes the Newton
quadratic model exactly when it equals the inverse-form Newton direction. -/
theorem isMinOn_matrixQuadraticModel_iff_eq_matrixDirection
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hGk : (G xk).PosDef)
    (s : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (matrixQuadraticModel f xk G) Set.univ s ↔
      s = matrixDirection f xk G := by
  rw [← isMatrixDirectionAt_iff_eq_matrixDirection f xk G hGk.isUnit s]
  exact isMinOn_matrixQuadraticModel_iff_isMatrixDirectionAt f xk G hGk s

/-- The Newton update adds the inverse-form direction to the base point,
subtracting the action of the inverse supplied matrix on the gradient. -/
@[expose] def matrixUpdate (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  xk + matrixDirection f xk G

/-- The Newton update is the current iterate plus the Newton direction. -/
theorem matrixUpdate_eq_add_direction
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    matrixUpdate f xk G = xk + matrixDirection f xk G := rfl

/-- The Newton update can be written directly with the inverse Hessian and gradient. -/
theorem matrixUpdate_eq_sub_inv_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    matrixUpdate f xk G =
      xk - Matrix.toEuclideanLin ((G xk)⁻¹) (∇ f xk) := by
  rw [matrixUpdate_eq_add_direction, matrixDirection_eq_neg_inv_apply, sub_eq_add_neg]

/-- For a positive-definite supplied matrix and a nonzero gradient,
the inner product of the gradient with the inverse-form Newton direction is negative. -/
theorem matrixDirection_inner_gradient_neg
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hGk : (G xk).PosDef) (hgk : ∇ f xk ≠ 0) :
    inner ℝ (∇ f xk) (matrixDirection f xk G) < 0 := by
  have hgk' : (∇ f xk).ofLp ≠ 0 := by
    simpa using hgk
  rw [matrixDirection_eq_neg_inv_apply, inner_neg_right,
    Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
  exact neg_neg_of_pos (hGk.inv.dotProduct_mulVec_pos hgk')

/-- The supplied matrix field represents the Hessian at `xk` when its Euclidean
operator is the Fréchet derivative of the gradient at `xk`. -/
@[expose] def IsHessianMatrixAt (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasFDerivAt (∇ f)
    ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) (G xk)) xk

/-- A matrix field `H` represents the Hessian of `f` when its Euclidean action is the
Fréchet derivative of the gradient at every point. -/
@[expose] def IsHessianMatrixField (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, IsHessianMatrixAt f x H

end Newton
