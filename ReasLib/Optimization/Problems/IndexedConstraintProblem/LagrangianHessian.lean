/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.EuclideanKKT
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Hessian of the indexed Lagrangian

At a fixed multiplier, the Euclidean Lagrangian Hessian is the derivative of
the gradient with respect to the primal variable. The associated quadratic
form pairs each direction with its image under this Hessian. If the objective
and every constraint are `C²` at the base point, so is the Euclidean
Lagrangian.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 8.
-/

@[expose] public section
noncomputable section
open InnerProductSpace
open scoped Gradient
namespace ReasLib.IndexedConstraintProblem

variable {ι : Type*} [Fintype ι] {n : ℕ} {E I : Set ι}
local notation "Point" => Fin n → ℝ
local notation "EPoint" => EuclideanSpace ℝ (Fin n)
local notation "Multiplier" => ι → ℝ

/-- The Euclidean Hessian of the indexed Lagrangian at the given point and multiplier. -/
noncomputable abbrev lagrangianHessianAt
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar : Point) (lamStar : Multiplier) : EPoint →L[ℝ] EPoint :=
  fderiv ℝ (gradient (problem.euclideanLagrangian lamStar)) (WithLp.toLp 2 xStar)

/-- The quadratic form `dᵀ ∇²ₓₓ L(xStar, lamStar) d` attached to
`problem.lagrangianHessianAt xStar lamStar`. -/
noncomputable abbrev lagrangianHessianQuadratic
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar : Point) (lamStar : Multiplier) (d : Point) : ℝ :=
  inner ℝ (WithLp.toLp 2 d)
    (problem.lagrangianHessianAt xStar lamStar (WithLp.toLp 2 d))

/-- Unfolding formula for `lagrangianHessianQuadratic`. -/
theorem lagrangianHessianQuadratic_eq
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar d : Point) (lamStar : Multiplier) :
    problem.lagrangianHessianQuadratic xStar lamStar d =
      inner ℝ (WithLp.toLp 2 d)
        (problem.lagrangianHessianAt xStar lamStar (WithLp.toLp 2 d)) :=
  rfl

/-- The Euclidean Lagrangian inherits the pointwise `C²`
regularity of the objective and the constraint functions at `xStar`. -/
lemma contDiffAt_euclideanLagrangian
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar : Point) (lamStar : Multiplier)
    (h_objective : ContDiffAt ℝ 2 problem.objective xStar)
    (h_constraints : ∀ i, ContDiffAt ℝ 2 (problem.constraint i) xStar) :
    ContDiffAt ℝ 2 (problem.euclideanLagrangian lamStar) (WithLp.toLp 2 xStar) := by
  have hcoordPoint (x : Point) :
      (EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 x) = x := by
    change (WithLp.toLp 2 x).ofLp = x
    exact WithLp.ofLp_toLp 2 x
  -- Transport the objective regularity through the Euclidean coordinate equivalence.
  have hcoordObjective :
      ContDiffAt ℝ 2
        (fun x : EPoint ↦ problem.objective ((EuclideanSpace.equiv (Fin n) ℝ) x))
        (WithLp.toLp 2 xStar) := by
    have hObjectiveAt :
        ContDiffAt ℝ 2 problem.objective
          ((EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 xStar)) := by
      simpa [hcoordPoint xStar] using h_objective
    exact hObjectiveAt.comp (WithLp.toLp 2 xStar) <|
      by
        simpa using
          (ContinuousLinearEquiv.contDiff
            (EuclideanSpace.equiv (Fin n) ℝ)).contDiffAt
  -- Each constraint term has the same transported regularity, and multiplying by `lamStar i`
  -- does not change the `C²` status.
  have hcoordConstraint :
      ∀ i : ι,
        ContDiffAt ℝ 2
          (fun x : EPoint ↦
            lamStar i * problem.constraint i ((EuclideanSpace.equiv (Fin n) ℝ) x))
          (WithLp.toLp 2 xStar) := by
    intro i
    have hConstraintAt :
        ContDiffAt ℝ 2 (problem.constraint i)
          ((EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 xStar)) := by
      simpa [hcoordPoint xStar] using h_constraints i
    have hConstraintCoord :
        ContDiffAt ℝ 2
          (fun x : EPoint ↦ problem.constraint i ((EuclideanSpace.equiv (Fin n) ℝ) x))
          (WithLp.toLp 2 xStar) :=
      hConstraintAt.comp (WithLp.toLp 2 xStar) <|
        by
          simpa using
            (ContinuousLinearEquiv.contDiff
              (EuclideanSpace.equiv (Fin n) ℝ)).contDiffAt
    simpa [smul_eq_mul] using hConstraintCoord.const_smul (lamStar i)
  have hconstraintSum :
      ContDiffAt ℝ 2
        (fun x : EPoint ↦
          ∑ i ∈ Finset.univ,
            lamStar i * problem.constraint i ((EuclideanSpace.equiv (Fin n) ℝ) x))
        (WithLp.toLp 2 xStar) := by
    exact ContDiffAt.sum fun i _ ↦ hcoordConstraint i
  -- Expanding the Euclidean Lagrangian reduces the claim to the objective-minus-sum formula.
  simpa [problem.euclideanLagrangian_eq_objective_sub_sum, euclideanObjective, euclideanConstraint] using
    hcoordObjective.sub hconstraintSum

end ReasLib.IndexedConstraintProblem
