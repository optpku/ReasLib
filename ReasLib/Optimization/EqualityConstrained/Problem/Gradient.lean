/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.EqualityConstrained.Problem
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Constraint gradients, operators and derivatives

This identifies the matrix of constraint gradients with the operator
acting on multipliers. Its adjoint differentiates the vector of constraint
values. The differentiability statements use componentwise hypotheses.
-/

public section

noncomputable section

namespace EqualityConstrainedProblem

open ContinuousLinearMap

variable {n m : ℕ} (p : EqualityConstrainedProblem n m)

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)

/-- The constraint-gradient matrix, acting on the multiplier space. -/
@[expose] def constraintGradientOperator (x : X) : Y →L[ℝ] X :=
  (Matrix.toEuclideanLin (p.constraintGradientMatrix x)).toContinuousLinearMap

theorem constraintGradientOperator_apply (x : X) (y : Y) :
    p.constraintGradientOperator x y = p.constraintGradientCombination x y := by
  change Matrix.toEuclideanLin (p.constraintGradientMatrix x) y = _
  ext i
  simp [constraintGradientCombination,Matrix.toEuclideanLin,Matrix.toLpLin_apply,
    Matrix.mulVec,dotProduct,constraintGradientMatrix_apply,mul_comm]

theorem adjoint_constraintGradientOperator (x : X) :
    (adjoint (p.constraintGradientOperator x)).toLinearMap =
      Matrix.toEuclideanLin (p.constraintGradientMatrix x).transpose := by
  rw [← adjoint_toLinearMap]
  change LinearMap.adjoint (Matrix.toEuclideanLin (p.constraintGradientMatrix x)) = _
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp

theorem adjoint_constraintGradientOperator_apply (x v : X) (i : Fin m) :
    adjoint (p.constraintGradientOperator x) v i =
      inner ℝ (gradient (p.constraint i) x) v := by
  change (adjoint (p.constraintGradientOperator x)).toLinearMap v i = _
  rw [adjoint_constraintGradientOperator,EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,constraintGradientMatrix_apply,mul_comm]

theorem contDiff_constraintVector {k : WithTop ℕ∞} (hc : ∀ i, ContDiff ℝ k (p.constraint i)) :
    ContDiff ℝ k p.constraintVector := by
  rw [contDiff_euclidean]
  exact fun i => hc i

theorem hasFDerivAt_constraintVector {x : X}
    (hc : ∀ i, DifferentiableAt ℝ (p.constraint i) x) :
    HasFDerivAt p.constraintVector (adjoint (p.constraintGradientOperator x)) x := by
  have h : DifferentiableAt ℝ p.constraintVector x := by
    rw [differentiableAt_euclidean]
    exact fun i => hc i
  have he : fderiv ℝ p.constraintVector x = adjoint (p.constraintGradientOperator x) := by
    ext v i
    have hi := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h.hasFDerivAt).unique
      (hc i).hasFDerivAt
    rw [adjoint_constraintGradientOperator_apply,inner_gradient_left]
    exact DFunLike.congr_fun hi v
  rw [← he]
  exact h.hasFDerivAt

/-- Taking one derivative of the constraint vector and then its adjoint
gives the matrix-based operator, with the expected smoothness. -/
theorem contDiff_constraintGradientOperator {k : WithTop ℕ∞}
    (hc : ∀ i, ContDiff ℝ (k+1) (p.constraint i)) :
    ContDiff ℝ k p.constraintGradientOperator := by
  have he : p.constraintGradientOperator =
      fun x => adjoint (fderiv ℝ p.constraintVector x) := by
    funext x
    have h := p.hasFDerivAt_constraintVector
      (x := x) (fun i => (hc i).differentiable (by simp) x)
    rw [h.fderiv,adjoint_adjoint]
  rw [he]
  exact (adjoint : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] Y →L[ℝ] X).contDiff.comp
    ((p.contDiff_constraintVector hc).fderiv_right le_rfl)

/-- The Lagrangian gradient, computed from the componentwise derivatives. -/
theorem hasGradientAt_lagrangian {x : X} (y : Y)
    (hf : DifferentiableAt ℝ p.objective x)
    (hc : ∀ i, DifferentiableAt ℝ (p.constraint i) x) :
    HasGradientAt (fun z => p.lagrangian z y)
      (gradient p.objective x - p.constraintGradientOperator x y) x := by
  have he : HasGradientAt (fun z => inner ℝ y (p.constraintVector z))
      (p.constraintGradientOperator x y) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hg := (InnerProductSpace.toDual ℝ Y y).hasFDerivAt.comp x
      (p.hasFDerivAt_constraintVector hc)
    convert! hg using 1
    ext v
    exact (adjoint_inner_right (p.constraintGradientOperator x) y v).symm
  have h (z : X) : p.lagrangian z y = p.objective z - inner ℝ y (p.constraintVector z) := by
    simp [lagrangian,PiLp.inner_apply,mul_comm]
  simp_rw [h]
  rw [hasGradientAt_iff_hasFDerivAt,map_sub]
  exact hf.hasGradientAt.hasFDerivAt.sub he.hasFDerivAt

/-- At a KKT pair the objective gradient is in the range of the constraint
gradient operator, with coefficient vector the given multiplier. -/
theorem IsKKTPoint.objective_gradient {x : X} {y : Y} (h : p.IsKKTPoint x y)
    (hf : DifferentiableAt ℝ p.objective x)
    (hc : ∀ i, DifferentiableAt ℝ (p.constraint i) x) :
    gradient p.objective x = p.constraintGradientOperator x y :=
  sub_eq_zero.mp ((p.hasGradientAt_lagrangian y hf hc).gradient.symm.trans h.stationarity)

end EqualityConstrainedProblem
