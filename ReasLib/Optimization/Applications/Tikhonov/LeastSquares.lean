module

public import ReasLib.Optimization.Applications.Tikhonov.Quadratic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

public section

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The regularized least-squares objective for a real matrix `K`, datum `d`,
and weight `α` is the quadratic Tikhonov functional with the matrix-induced
continuous linear map and half the identity as penalty operator. -/
abbrev regularizedLeastSquaresObjective
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    EuclideanSpace ℝ n → ℝ :=
  K.toEuclideanLin.toContinuousLinearMap.tikhonovFunctional
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)) d α

/-- At a parameter vector `f`, the regularized least-squares objective is half
the squared residual norm plus `α / 2` times the squared parameter norm. -/
@[simp] theorem regularizedLeastSquaresObjective_apply
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) (f : EuclideanSpace ℝ n) :
    K.regularizedLeastSquaresObjective d α f =
      ‖K.toEuclideanLin f - d‖ ^ 2 / 2 + (α / 2) * ‖f‖ ^ 2 := by
  rw [regularizedLeastSquaresObjective, ContinuousLinearMap.tikhonovFunctional_def]
  change ‖K.toEuclideanLin f - d‖ ^ 2 / 2 + α * inner ℝ ((1 / 2 : ℝ) • f) f =
    ‖K.toEuclideanLin f - d‖ ^ 2 / 2 + (α / 2) * ‖f‖ ^ 2
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring_nf

end Matrix
