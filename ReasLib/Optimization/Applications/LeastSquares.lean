/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

/-!
# Least-squares loss and residual norms

For a matrix system `A x = b`, the module relates the Euclidean residual
`A x - b` to its coordinate expression. It defines data-fitting objectives
using a general additive group norm and the Euclidean norm, and identifies
the squared Euclidean version with the nonlinear least-squares objective
of the residual map. It also gives the two coordinate `ℓ¹` penalties
`‖D x‖₁` and `λ ‖x‖₁` used with the least-squares loss.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

noncomputable section

variable {m n p : ℕ}

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (D : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ)

/-- The least-squares loss is half the squared Euclidean norm of the residual `A x - b`. -/
abbrev least_squares_loss : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ (2 : ℕ)

/-- The analysis `ℓ¹` penalty is the Euclidean-coordinate `ℓ¹` norm of `D x`. -/
abbrev analysis_l1_penalty : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ EuclideanSpace.l1Norm (D.toEuclideanLin x)

/-- The ambient `ℓ¹` regularizer is the Euclidean-coordinate `ℓ¹` norm scaled by `lam`. -/
abbrev ambient_l1_regularizer (n : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ lam * EuclideanSpace.l1Norm x

/-- Evaluating the least-squares loss gives half the squared Euclidean residual norm. -/
@[simp] theorem least_squares_loss_apply (x : EuclideanSpace ℝ (Fin n)) :
    least_squares_loss A b x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ (2 : ℕ) :=
  rfl

/-- Evaluating the analysis `ℓ¹` penalty gives the Euclidean-coordinate `ℓ¹` norm of `D x`. -/
@[simp] theorem analysis_l1_penalty_apply (x : EuclideanSpace ℝ (Fin n)) :
    analysis_l1_penalty D x = EuclideanSpace.l1Norm (D.toEuclideanLin x) :=
  rfl

/-- Evaluating the ambient `ℓ¹` regularizer gives `lam` times the Euclidean-coordinate `ℓ¹` norm. -/
@[simp] theorem ambient_l1_regularizer_apply (x : EuclideanSpace ℝ (Fin n)) :
    ambient_l1_regularizer n lam x = lam * EuclideanSpace.l1Norm x :=
  rfl

namespace Matrix

/-- The residual vector `A x - b` for the linear system `A x = b`, viewed as a point of
`EuclideanSpace ℝ (Fin m)`. -/
def linearResidual {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin A x - b

/-- Evaluating `linearResidual A b x` gives the canonical Euclidean residual
`Matrix.toEuclideanLin A x - b`. -/
theorem linearResidual_apply {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    linearResidual A b x = Matrix.toEuclideanLin A x - b := rfl

/-- The canonical Euclidean residual `Matrix.toEuclideanLin A x - b` agrees with the coordinate
formula `WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp)`. -/
theorem linearResidual_eq_coordinate {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    linearResidual A b x = WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp) := by
  rw [linearResidual, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rfl

/-- For the linear system `A x = b` and an additive group norm `ν` on the Euclidean
residual space, the data-fitting objective maps `x` to `ν (A.toEuclideanLin x - b)`. -/
def residualNorm {n m : ℕ}
    (ν : AddGroupNorm (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ ν (linearResidual A b x)

/-- Evaluating `residualNorm ν A b` unfolds to the canonical residual norm
`ν (Matrix.toEuclideanLin A x - b)`. -/
theorem residualNorm_apply {n m : ℕ}
    (ν : AddGroupNorm (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    residualNorm ν A b x =
      ν (Matrix.toEuclideanLin A x - b) := rfl

/-- The data-fitting objective may also be read in coordinates as
`x ↦ ν (WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp))`. -/
theorem residualNorm_eq_coordinate {n m : ℕ}
    (ν : AddGroupNorm (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    residualNorm ν A b x =
      ν (WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp)) := by
  calc
    residualNorm ν A b x = ν (linearResidual A b x) := rfl
    _ = ν (WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp)) :=
      congrArg ν (linearResidual_eq_coordinate A b x)

/-- The data-fitting objective for `A x = b` with the Euclidean norm is
`x ↦ ‖A.toEuclideanLin x - b‖`. -/
def euclideanResidualNorm {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  residualNorm (normAddGroupNorm (EuclideanSpace ℝ (Fin m))) A b

/-- Evaluating `euclideanResidualNorm A b` unfolds to the Euclidean norm of the canonical
residual `Matrix.toEuclideanLin A x - b`. -/
theorem euclideanResidualNorm_apply {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanResidualNorm A b x = ‖Matrix.toEuclideanLin A x - b‖ := rfl

/-- The Euclidean residual objective is also the Euclidean norm of the coordinate residual
`WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp)`. -/
theorem euclideanResidualNorm_eq_coordinate {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanResidualNorm A b x = ‖WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp)‖ := by
  calc
    euclideanResidualNorm A b x = ‖linearResidual A b x‖ := rfl
    _ = ‖WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp)‖ :=
      congrArg norm (linearResidual_eq_coordinate A b x)

/-- `euclideanResidualNorm A b` is the Euclidean-norm specialization of
`residualNorm`. -/
theorem residualNorm_eq_euclideanResidualNorm {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    residualNorm (normAddGroupNorm (EuclideanSpace ℝ (Fin m))) A b =
      euclideanResidualNorm A b := rfl

/-- The nonlinear least-squares objective evaluated at the matrix residual
is half the square of the Euclidean residual norm objective. -/
theorem nonlinearLeastSquares_apply_residual {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearLeastSquaresObjective (linearResidual A b) x =
      ((1 : ℝ) / 2) * (euclideanResidualNorm A b x) ^ (2 : ℕ) := by
  calc
    nonlinearLeastSquaresObjective (linearResidual A b) x
        = ((1 : ℝ) / 2) * ‖linearResidual A b x‖ ^ (2 : ℕ) :=
          nonlinearLeastSquaresObjective_eq_half_norm_sq (linearResidual A b) x
    _ = ((1 : ℝ) / 2) * (euclideanResidualNorm A b x) ^ (2 : ℕ) := by
      rfl

end Matrix
