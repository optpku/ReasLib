/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Chenyi Li
-/

module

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
