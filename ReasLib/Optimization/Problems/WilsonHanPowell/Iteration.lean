/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import ReasLib.Optimization.Problems.WilsonHanPowell.Stage
public import ReasLib.Optimization.QuasiNewton

/-!
# Wilson–Han–Powell SQP iterations

A recorded run for an equality-constrained problem solves a quadratic
model over the linearized constraints at each stage. When the direction
exceeds the stopping tolerance, a step is chosen by an inexact line
search on the ℓ¹ exact penalty with summable errors.

The module identifies the stored derivatives with objective, constraint,
and Lagrangian gradients. It also gives stage formulas for the trial point,
the multiplier update from the next constraint Jacobian, and the
quasi-Newton update using the displacement and Lagrangian gradient
difference. Auxiliary lemmas describe convex combinations used to modify
the secant vector.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 12.
-/

@[expose] public section

noncomputable section

open ReasLib.Optimization (WilsonHanPowellSubproblem)
open ReasLib.Optimization.Constraints (MixedConstraintProblem)
open ReasLib.Optimization.WilsonHanPowell

/-- A recorded Wilson–Han–Powell SQP run for an objective `f` and equality constraint map `c`.
The run stores positive penalty weight `σ` and step bound `δ`, nonnegative tolerance `ε`,
initial point `x₁` and initial Hessian approximation `B₁`, and stage-indexed iterates `x_k`,
directions `d_k`, step sizes `α_k`, multipliers `λ_k`, Hessian approximations `B_k`, line-search
errors `ε_k`, objective gradients `g_k`, constraint Jacobians `A_k`, and primal Lagrangian
gradients `∇ₓ L(x_k, λ)`.

At every stage `k ≥ 1`, `d_k` solves the equality-constrained quadratic subproblem built
from `g_k`, `B_k`, `c(x_k)`, and `A_k`. If `‖d_k‖ ≤ ε` the stage terminates. Otherwise
`α_k ∈ [0, δ]` satisfies the inexact ℓ¹ exact-penalty comparison with additive error `ε_k`,
and `x_(k + 1) = x_k + α_k d_k`. The multiplier update uses the invertible next-stage normal
matrix and takes the value `-((A_(k + 1)ᵀ * A_(k + 1))⁻¹ * (A_(k + 1)ᵀ * g_(k + 1)))`.
The prescribed quasi-Newton update uses `B_k`, the displacement `s_k = α_k d_k`, and
`y_k = ∇ₓ L(x_(k + 1), λ_(k + 1)) - ∇ₓ L(x_k, λ_(k + 1))`.
The errors from stage one onward are nonnegative and summable. -/
structure WilsonHanPowellMethod (n m : ℕ) where
  objectiveFunction : EuclideanSpace ℝ (Fin n) → ℝ
  constraintFunction : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  objectiveGradient : ℕ → EuclideanSpace ℝ (Fin n)
  constraintJacobian : ℕ → Matrix (Fin n) (Fin m) ℝ
  lagrangianGradient : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  quasiNewtonUpdate
      (B : Matrix (Fin n) (Fin n) ℝ)
      (s y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ
  sigma : ℝ
  delta : ℝ
  tolerance : ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  initialHessianApproximation : Matrix (Fin n) (Fin n) ℝ
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  direction : ℕ → EuclideanSpace ℝ (Fin n)
  stepSize : ℕ → ℝ
  multiplier : ℕ → EuclideanSpace ℝ (Fin m)
  hessianApproximation : ℕ → Matrix (Fin n) (Fin n) ℝ
  lineSearchError : ℕ → ℝ
  objectiveGradient_stage_spec (k : ℕ) (hk : 1 ≤ k) :
    HasGradientAt
      objectiveFunction
      (objectiveGradient k)
      (iterate k)
  constraintJacobian_stage_spec (k : ℕ) (hk : 1 ≤ k) (i : Fin m) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ constraintFunction y i)
      (constraintGradient (constraintJacobian k) i)
      (iterate k)
  lagrangianGradient_stage_spec
      (k : ℕ) (hk : 1 ≤ k) (lam : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        lagrangian objectiveFunction constraintFunction y lam)
      (lagrangianGradient k lam)
      (iterate k)
  sigma_pos : 0 < sigma
  delta_pos : 0 < delta
  tolerance_nonneg : 0 ≤ tolerance
  iterate_one : iterate 1 = initialPoint
  hessianApproximation_one : hessianApproximation 1 = initialHessianApproximation
  direction_solution (k : ℕ) (hk : 1 ≤ k) :
    IsStageSearchDirection
      (objectiveGradient k)
      (hessianApproximation k)
      (constraintFunction (iterate k))
      (constraintJacobian k)
      (direction k)
  lineSearchError_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ lineSearchError k
  lineSearchError_summable : Summable fun k : ℕ ↦ lineSearchError (k + 1)
  multiplierUpdateMatrix_isUnit
      (k : ℕ) (hk : 1 ≤ k) (h_continue : ¬ ‖direction k‖ ≤ tolerance) :
    IsUnit
      (normalMatrix
        (constraintJacobian (k + 1)))
  approximatePenaltyStep_spec
      (k : ℕ) (hk : 1 ≤ k) (h_continue : ¬ ‖direction k‖ ≤ tolerance) :
    IsApproximatePenaltyStep
      (fun x σ ↦
        (wilsonHanPowellPenaltyProblem objectiveFunction constraintFunction).nonsmoothExactPenalty
          EuclideanSpace.l1Norm σ x)
      (iterate k)
      (direction k)
      sigma
      delta
      (stepSize k)
      (lineSearchError k)
  iterate_succ_eq_trialPoint_spec
      (k : ℕ) (hk : 1 ≤ k) (h_continue : ¬ ‖direction k‖ ≤ tolerance) :
    iterate (k + 1) =
      trialPoint
        (iterate k)
        (direction k)
        (stepSize k)
  multiplier_succ_eq_update_spec
      (k : ℕ) (hk : 1 ≤ k) (h_continue : ¬ ‖direction k‖ ≤ tolerance) :
    multiplier (k + 1) =
      multiplierUpdate
        (constraintJacobian (k + 1))
        (objectiveGradient (k + 1))
  hessianApproximation_succ_eq_update_spec
      (k : ℕ) (hk : 1 ≤ k) (h_continue : ¬ ‖direction k‖ ≤ tolerance) :
    hessianApproximation (k + 1) =
      quasiNewtonUpdate
        (hessianApproximation k)
        (stepVector
          (direction k)
          (stepSize k))
        (lagrangianGradient (k + 1) (multiplier (k + 1)) -
          lagrangianGradient k (multiplier (k + 1)))

/-- The objective value at stage `k` is `f(x_k)`. -/
def WilsonHanPowellMethod.objectiveValueAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) : ℝ :=
  method.objectiveFunction (method.iterate k)

/-- The recorded objective gradient `g_k`, which is the gradient at `x_k` for `k ≥ 1`. -/
def WilsonHanPowellMethod.gradientAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  method.objectiveGradient k

/-- The constraint vector at stage `k` is `c(x_k)`. -/
def WilsonHanPowellMethod.constraintValueAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  method.constraintFunction (method.iterate k)

/-- The recorded Jacobian `A_k`, whose columns are the constraint gradients at `x_k` for `k ≥ 1`. -/
def WilsonHanPowellMethod.constraintJacobianAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    Matrix (Fin n) (Fin m) ℝ :=
  method.constraintJacobian k

/-- The run's objective and constraints as a mixed problem with all `m` constraints equalities. -/
def WilsonHanPowellMethod.toStandardPenaltyProblem {n m : ℕ}
    (method : WilsonHanPowellMethod n m) : MixedConstraintProblem n m :=
  wilsonHanPowellPenaltyProblem method.objectiveFunction method.constraintFunction

/-- The quadratic subproblem objective at stage `k` built from `g_k` and `B_k`. -/
def WilsonHanPowellMethod.subproblemObjective {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  stageObjective
    (method.gradientAt k)
    (method.hessianApproximation k)

/-- The linearized equality feasibility predicate at stage `k` built from `c(x_k)` and `A_k`. -/
def WilsonHanPowellMethod.subproblemFeasible {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) → Prop :=
  stageFeasible
    (method.constraintValueAt k)
    (method.constraintJacobianAt k)

/-- The bundled quadratic subproblem at stage `k` with `m` equalities and no inequalities. -/
def WilsonHanPowellMethod.subproblemAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    WilsonHanPowellSubproblem n m 0 :=
  stageSubproblem
    (method.gradientAt k)
    (method.hessianApproximation k)
    (method.constraintValueAt k)
    (method.constraintJacobianAt k)

/-- The recorded direction `d_k` is a solution of the equality-constrained subproblem at stage `k`. -/
def WilsonHanPowellMethod.isSearchDirectionAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) : Prop :=
  IsStageSearchDirection
    (method.gradientAt k)
    (method.hessianApproximation k)
    (method.constraintValueAt k)
    (method.constraintJacobianAt k)
    (method.direction k)

/-- The constraint map of the run's mixed problem is the original constraint vector `c(x)`. -/
@[simp] theorem WilsonHanPowellMethod.toStandardPenaltyProblem_constraintMap {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    method.toStandardPenaltyProblem.constraintMap x = method.constraintFunction x :=
  penaltyProblem_constraintMap method.objectiveFunction method.constraintFunction x

/-- Since the run has only equality constraints, its mixed problem's signed violation is `c(x)`. -/
@[simp] theorem WilsonHanPowellMethod.toStandardPenaltyProblem_constraintViolation {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    method.toStandardPenaltyProblem.constraintViolation x = method.constraintFunction x :=
  penaltyProblem_constraintViolation method.objectiveFunction method.constraintFunction x

/-- The run's nonsmooth exact penalty with the coordinate ℓ¹ kernel is `f(x) + σ * ‖c(x)‖₁`. -/
@[simp] theorem WilsonHanPowellMethod.toStandardPenaltyProblem_nonsmoothExactPenalty_apply
    {n m : ℕ} (method : WilsonHanPowellMethod n m)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    method.toStandardPenaltyProblem.nonsmoothExactPenalty EuclideanSpace.l1Norm σ x =
      method.objectiveFunction x + σ * EuclideanSpace.l1Norm (method.constraintFunction x) :=
  penaltyProblem_nonsmoothExactPenalty_apply method.objectiveFunction method.constraintFunction x σ

/-- At every stage `k ≥ 1`, the recorded objective gradient is a gradient of `f` at `x_k`. -/
theorem WilsonHanPowellMethod.objectiveGradient_hasGradientAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) (hk : 1 ≤ k) :
    HasGradientAt
      method.objectiveFunction
      (method.objectiveGradient k)
      (method.iterate k) :=
  method.objectiveGradient_stage_spec k hk

/-- At every stage `k ≥ 1`, each column of the recorded Jacobian is the gradient of its
constraint component at `x_k`. -/
theorem WilsonHanPowellMethod.constraintJacobian_hasGradientAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (k : ℕ) (hk : 1 ≤ k) (i : Fin m) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ method.constraintFunction y i)
      (constraintGradient
        (method.constraintJacobian k) i)
      (method.iterate k) :=
  method.constraintJacobian_stage_spec k hk i

/-- At every stage `k ≥ 1` and multiplier `λ`, the recorded primal Lagrangian gradient is a
gradient of `x ↦ f(x) + λᵀ c(x)` at `x_k`. -/
theorem WilsonHanPowellMethod.lagrangianGradient_hasGradientAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (k : ℕ) (hk : 1 ≤ k) (lam : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        lagrangian
          method.objectiveFunction
          method.constraintFunction
          y
          lam)
      (method.lagrangianGradient k lam)
      (method.iterate k) :=
  method.lagrangianGradient_stage_spec k hk lam

/-- The stopping test at stage `k` is `‖d_k‖ ≤ ε`. -/
def WilsonHanPowellMethod.terminatedAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) : Prop :=
  ‖method.direction k‖ ≤ method.tolerance

/-- Stage `k` terminates exactly when the norm of its direction is at most the tolerance. -/
theorem WilsonHanPowellMethod.terminatedAt_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.terminatedAt k ↔ ‖method.direction k‖ ≤ method.tolerance := Iff.rfl

/-- At every stage `k ≥ 1`, the recorded direction solves the equality-constrained quadratic
subproblem. -/
theorem WilsonHanPowellMethod.direction_solution_at {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k) :
    method.isSearchDirectionAt k :=
  method.direction_solution k hk

/-- The subproblem objective at stage `k` is the quadratic model built from `g_k` and `B_k`. -/
theorem WilsonHanPowellMethod.subproblemObjective_eq_stageObjective {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.subproblemObjective k =
      stageObjective
        (method.gradientAt k)
        (method.hessianApproximation k) := rfl

/-- Subproblem feasibility at stage `k` is the linearized equality condition
`c(x_k) + A_kᵀ d = 0`. -/
theorem WilsonHanPowellMethod.subproblemFeasible_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ)
    (d : EuclideanSpace ℝ (Fin n)) :
    method.subproblemFeasible k d ↔
      stageFeasible
        (method.constraintValueAt k)
        (method.constraintJacobianAt k)
        d := Iff.rfl

/-- The bundled subproblem objective at the coordinates of a direction recovers the quadratic
model on Euclidean directions. -/
theorem WilsonHanPowellMethod.subproblemAt_objective_eq {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) (d : EuclideanSpace ℝ (Fin n)) :
    (method.subproblemAt k).objective d.ofLp = method.subproblemObjective k d := rfl

/-- A direction's coordinates belong to the bundled feasible set exactly when
`c(x_k) + A_kᵀ d = 0`. -/
theorem WilsonHanPowellMethod.mem_subproblemAt_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) (d : EuclideanSpace ℝ (Fin n)) :
    d.ofLp ∈ (method.subproblemAt k).feasibleSet ↔ method.subproblemFeasible k d := by
  simpa [WilsonHanPowellMethod.subproblemAt, WilsonHanPowellMethod.subproblemFeasible]
    using mem_stageSubproblem_feasibleSet_iff
      (method.gradientAt k)
      (method.hessianApproximation k)
      (method.constraintValueAt k)
      (method.constraintJacobianAt k)
      d

/-- The recorded search direction predicate is equivalent to bundled subproblem optimality
of the coordinates of `d_k`. -/
theorem WilsonHanPowellMethod.isSearchDirectionAt_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.isSearchDirectionAt k ↔
      (method.subproblemAt k).IsSolution (method.direction k).ofLp := Iff.rfl

/-- At every stage `k ≥ 1`, the recorded direction belongs to the quadratic subproblem's
feasible set in coordinates. -/
theorem WilsonHanPowellMethod.direction_mem_subproblemAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k) :
    (method.direction k).ofLp ∈ (method.subproblemAt k).feasibleSet := by
  exact ((WilsonHanPowellSubproblem.isSolution_iff _ _).mp
    ((method.isSearchDirectionAt_iff k).mp (method.direction_solution_at hk))).1

/-- At every stage `k ≥ 1`, the coordinates of the recorded direction globally minimize the
subproblem objective over its feasible set. -/
theorem WilsonHanPowellMethod.direction_minimizes_subproblemAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k) :
    IsMinOn
      (method.subproblemAt k).objective
      (method.subproblemAt k).feasibleSet
      (method.direction k).ofLp := by
  exact ((WilsonHanPowellSubproblem.isSolution_iff _ _).mp
    ((method.isSearchDirectionAt_iff k).mp (method.direction_solution_at hk))).2

/-- The test that the recorded step size in `[0, δ]` minimizes the ℓ¹ exact penalty along
`x_k + α d_k` up to the recorded additive error. -/
def WilsonHanPowellMethod.approximatePenaltyStepAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) : Prop :=
  IsApproximatePenaltyStep
    (fun x σ ↦
      method.toStandardPenaltyProblem.nonsmoothExactPenalty EuclideanSpace.l1Norm σ x)
    (method.iterate k)
    (method.direction k)
    method.sigma
    method.delta
    (method.stepSize k)
    (method.lineSearchError k)

/-- The stage step test is the inexact comparison on `[0, δ]` for the run's ℓ¹ exact penalty,
using the recorded step size and error. -/
theorem WilsonHanPowellMethod.approximatePenaltyStepAt_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.approximatePenaltyStepAt k ↔
      IsApproximatePenaltyStep
        (fun x σ ↦
          method.toStandardPenaltyProblem.nonsmoothExactPenalty EuclideanSpace.l1Norm σ x)
        (method.iterate k)
        (method.direction k)
        method.sigma
        method.delta
        (method.stepSize k)
        (method.lineSearchError k) := Iff.rfl

/-- The quasi-Newton displacement at stage `k` is `s_k = α_k d_k`. -/
def WilsonHanPowellMethod.stepVectorAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  stepVector (method.direction k) (method.stepSize k)

/-- The stage displacement is the recorded direction scaled by the recorded step size. -/
theorem WilsonHanPowellMethod.stepVectorAt_eq {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.stepVectorAt k =
      stepVector (method.direction k) (method.stepSize k) := rfl

/-- The quasi-Newton secant vector is
`y_k = ∇ₓ L(x_(k + 1), λ_(k + 1)) - ∇ₓ L(x_k, λ_(k + 1))`. -/
def WilsonHanPowellMethod.gradientDifferenceAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  method.lagrangianGradient (k + 1) (method.multiplier (k + 1)) -
    method.lagrangianGradient k (method.multiplier (k + 1))

/-- The stage secant vector subtracts the primal Lagrangian gradient at the current iterate
from that at the next iterate, both at the next multiplier. -/
theorem WilsonHanPowellMethod.gradientDifferenceAt_eq {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.gradientDifferenceAt k =
      method.lagrangianGradient (k + 1) (method.multiplier (k + 1)) -
        method.lagrangianGradient k (method.multiplier (k + 1)) := rfl

/-- The Hessian-side comparison vector `B_k s_k` is the Euclidean matrix action of the
recorded Hessian approximation `B_k` on the displacement `s_k`. -/
def WilsonHanPowellMethod.hessianStepImageAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (method.hessianApproximation k).toEuclideanLin (method.stepVectorAt k)

/-- The Hessian-side comparison vector unfolds to `B_k s_k` via `Matrix.toEuclideanLin`. -/
@[simp] theorem WilsonHanPowellMethod.hessianStepImageAt_eq {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.hessianStepImageAt k =
      (method.hessianApproximation k).toEuclideanLin (method.stepVectorAt k) :=
  rfl

/-- The modified secant vector at stage `k` is the weighted sum of the recorded gradient
difference `y_k` and an explicit comparison vector, with independent real weights. -/
def WilsonHanPowellMethod.modifiedSecantVectorAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (α β : ℝ) (k : ℕ) (comparison : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  BFGS.modifiedSecantVector α β (method.gradientDifferenceAt k) comparison

/-- The stagewise modified secant vector is the BFGS weighted sum `α • y_k + β • c`,
using the recorded gradient difference `y_k` and comparison vector `c`. -/
@[simp] theorem WilsonHanPowellMethod.modifiedSecantVectorAt_eq {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (α β : ℝ) (k : ℕ) (comparison : EuclideanSpace ℝ (Fin n)) :
    method.modifiedSecantVectorAt α β k comparison =
      BFGS.modifiedSecantVector α β (method.gradientDifferenceAt k) comparison :=
  rfl

/-- With the Hessian image `B_k s_k` as the comparison vector, the modified secant
vector is `α • y_k + β • (B_k s_k)`. -/
theorem WilsonHanPowellMethod.modifiedSecantVectorAt_eq_hessianStepImage {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (α β : ℝ) (k : ℕ) :
    method.modifiedSecantVectorAt α β k (method.hessianStepImageAt k) =
      α • method.gradientDifferenceAt k + β • method.hessianStepImageAt k :=
  rfl

/-- With the displacement `s_k` as the comparison vector, the modified secant vector is
`α • y_k + β • s_k`. -/
theorem WilsonHanPowellMethod.modifiedSecantVectorAt_eq_stepVector {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (α β : ℝ) (k : ℕ) :
    method.modifiedSecantVectorAt α β k (method.stepVectorAt k) =
      α • method.gradientDifferenceAt k + β • method.stepVectorAt k :=
  rfl

/-- If stage `k ≥ 1` does not terminate, the recorded step satisfies the inexact ℓ¹
exact-penalty comparison with the stage's additive error. -/
theorem WilsonHanPowellMethod.approximatePenaltyStep_at {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.approximatePenaltyStepAt k :=
  method.approximatePenaltyStep_spec k hk hcont

/-- If stage `k ≥ 1` does not terminate, the next iterate is `x_(k + 1) = x_k + α_k d_k`. -/
theorem WilsonHanPowellMethod.iterate_succ_eq_trialPoint {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.iterate (k + 1) =
      trialPoint
        (method.iterate k)
        (method.direction k)
        (method.stepSize k) :=
  method.iterate_succ_eq_trialPoint_spec k hk hcont

/-- If stage `k ≥ 1` does not terminate, the next normal matrix
`A_(k + 1)ᵀ * A_(k + 1)` is a unit. -/
theorem WilsonHanPowellMethod.multiplierUpdateMatrix_isUnit_at {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    IsUnit (normalMatrix (method.constraintJacobianAt (k + 1))) :=
  method.multiplierUpdateMatrix_isUnit k hk hcont

/-- If stage `k ≥ 1` does not terminate, the new multiplier is given by the negative
normal-equations expression built from `A_(k + 1)` and `g_(k + 1)`. -/
theorem WilsonHanPowellMethod.multiplier_succ_eq_update {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.multiplier (k + 1) =
      multiplierUpdate
        (method.constraintJacobianAt (k + 1))
        (method.gradientAt (k + 1)) :=
  method.multiplier_succ_eq_update_spec k hk hcont

/-- If stage `k ≥ 1` does not terminate, the next Hessian approximation is obtained from
`B_k`, displacement `s_k`, and secant vector `y_k` by the recorded quasi-Newton formula. -/
theorem WilsonHanPowellMethod.hessianApproximation_succ_eq_update {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.hessianApproximation (k + 1) =
      method.quasiNewtonUpdate
        (method.hessianApproximation k)
        (method.stepVectorAt k)
        (method.gradientDifferenceAt k) := by
  simpa [WilsonHanPowellMethod.stepVectorAt, WilsonHanPowellMethod.gradientDifferenceAt] using
    method.hessianApproximation_succ_eq_update_spec k hk hcont
