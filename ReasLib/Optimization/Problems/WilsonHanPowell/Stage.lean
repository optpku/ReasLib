/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Optimization.Constraints.ExactPenalty
public import ReasLib.Optimization.Problems.WilsonHanPowell

/-!
# An equality-constrained Wilson–Han–Powell stage

The search direction minimizes a quadratic model under the linearized
equation `c + Aᵀ d = 0`, where the columns of `A` are constraint
gradients. The line search compares penalty values at trial points
`x + α • d` over a bounded interval with an additive tolerance. For the
equality-only problem the exact penalty is `f(x) + σ ‖c(x)‖₁`.

The module also gives the multiplier update using the Gram matrix
`Aᵀ * A` and the quasi-Newton displacement and Lagrangian gradient
difference at a fixed multiplier.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 12.
-/

@[expose] public section

noncomputable section

open ReasLib.Optimization.Constraints (MixedConstraintProblem)

namespace ReasLib.Optimization.WilsonHanPowell

/-- The trial point from `x` along direction `d` at step size `α` is `x + α • d`. -/
def trialPoint {E : Type*} [Add E] [SMul ℝ E]
    (x d : E) (α : ℝ) : E :=
  x + α • d

/-- A trial point is the current point plus the scaled direction. -/
theorem trialPoint_eq {E : Type*} [Add E] [SMul ℝ E]
    (x d : E) (α : ℝ) :
    trialPoint x d α = x + α • d := rfl

/-- An approximate penalty step lies in `[0, δ]` and attains a penalty value at weight `σ`
within the additive error `ε` of every trial step in that interval. -/
def IsApproximatePenaltyStep {E : Type*} [Add E] [SMul ℝ E]
    (penaltyFunction : E → ℝ → ℝ)
    (x d : E) (σ δ α ε : ℝ) : Prop :=
  α ∈ Set.Icc (0 : ℝ) δ ∧
    ∀ β : ℝ, β ∈ Set.Icc (0 : ℝ) δ →
      penaltyFunction (trialPoint x d α) σ ≤
        penaltyFunction (trialPoint x d β) σ + ε

/-- The approximate penalty-step criterion requires interval membership and the prescribed
additive-error comparison with every step in `[0, δ]`. -/
theorem isApproximatePenaltyStep_iff {E : Type*} [Add E] [SMul ℝ E]
    (penaltyFunction : E → ℝ → ℝ)
    (x d : E) (σ δ α ε : ℝ) :
    IsApproximatePenaltyStep penaltyFunction x d σ δ α ε ↔
      α ∈ Set.Icc (0 : ℝ) δ ∧
        ∀ β : ℝ, β ∈ Set.Icc (0 : ℝ) δ →
          penaltyFunction (trialPoint x d α) σ ≤
            penaltyFunction (trialPoint x d β) σ + ε := Iff.rfl

/-- The `i`th constraint gradient column of a Jacobian matrix `A` as a Euclidean vector. -/
def constraintGradient {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.col i)

/-- Coordinate `j` of the `i`th constraint gradient is the matrix entry `A j i`. -/
theorem constraintGradient_apply {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    constraintGradient A i j = A j i := rfl

end ReasLib.Optimization.WilsonHanPowell

/-- The mixed-constraint problem with objective `f` and all `m` components of `c`
designated as equality constraints. -/
def wilsonHanPowellPenaltyProblem {n m : ℕ}
    (objectiveFunction : EuclideanSpace ℝ (Fin n) → ℝ)
    (constraintFunction : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    MixedConstraintProblem n m where
  eqCount := m
  eqCount_le := le_rfl
  objective := objectiveFunction
  constraint := fun i x ↦ constraintFunction x i

namespace ReasLib.Optimization.WilsonHanPowell

/-- The constraint map of the equality-only mixed problem recovers the supplied vector `c(x)`. -/
@[simp] theorem penaltyProblem_constraintMap {n m : ℕ}
    (objectiveFunction : EuclideanSpace ℝ (Fin n) → ℝ)
    (constraintFunction : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (wilsonHanPowellPenaltyProblem objectiveFunction constraintFunction).constraintMap x =
      constraintFunction x := by
  ext i
  simp [wilsonHanPowellPenaltyProblem, MixedConstraintProblem.constraintMap]

/-- The signed violation vector of the equality-only mixed problem is `c(x)`, since every
coordinate is an equality constraint. -/
@[simp] theorem penaltyProblem_constraintViolation {n m : ℕ}
    (objectiveFunction : EuclideanSpace ℝ (Fin n) → ℝ)
    (constraintFunction : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (wilsonHanPowellPenaltyProblem objectiveFunction constraintFunction).constraintViolation x =
      constraintFunction x := by
  ext i
  simp [wilsonHanPowellPenaltyProblem, MixedConstraintProblem.constraintViolation]

/-- The nonsmooth exact penalty for the equality-only mixed problem is
`f(x) + σ * ‖c(x)‖₁` when the kernel is the coordinate ℓ¹ norm. -/
@[simp] theorem penaltyProblem_nonsmoothExactPenalty_apply {n m : ℕ}
    (objectiveFunction : EuclideanSpace ℝ (Fin n) → ℝ)
    (constraintFunction : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    (wilsonHanPowellPenaltyProblem objectiveFunction constraintFunction).nonsmoothExactPenalty
        EuclideanSpace.l1Norm σ x =
      objectiveFunction x + σ * EuclideanSpace.l1Norm (constraintFunction x) := by
  rw [MixedConstraintProblem.nonsmoothExactPenalty_apply, penaltyProblem_constraintViolation] <;>
    rfl

/-- The Lagrangian `L(x, λ) = f(x) + λᵀ c(x)` determined by the objective and constraints. -/
def lagrangian {n m : ℕ}
    (objectiveFunction : EuclideanSpace ℝ (Fin n) → ℝ)
    (constraintFunction : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  objectiveFunction x + dotProduct lam.ofLp (constraintFunction x).ofLp

/-- The Lagrangian evaluates to the objective plus the multiplier paired with the constraint vector. -/
theorem lagrangian_eq {n m : ℕ}
    (objectiveFunction : EuclideanSpace ℝ (Fin n) → ℝ)
    (constraintFunction : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    lagrangian objectiveFunction constraintFunction x lam =
      objectiveFunction x + dotProduct lam.ofLp (constraintFunction x).ofLp := rfl

/-- The quadratic model `gᵀ d + (1 / 2) dᵀ B d` from the objective gradient `g` and Hessian
approximation `B`. -/
def stageObjective {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun d ↦
    dotProduct g.ofLp d.ofLp +
      (1 / 2 : ℝ) * dotProduct d.ofLp (B.mulVec d.ofLp)

/-- Evaluating the quadratic model at a direction gives the sum of its linear and quadratic terms. -/
theorem stageObjective_apply {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    stageObjective g B d =
      dotProduct g.ofLp d.ofLp +
        (1 / 2 : ℝ) * dotProduct d.ofLp (B.mulVec d.ofLp) := rfl

/-- A direction is feasible for the linearized equality constraints if `c + Aᵀ d = 0`,
where `c` is the current constraint value and `A` is its Jacobian. -/
def stageFeasible {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin n) → Prop :=
  fun d ↦ c + WithLp.toLp 2 (A.transpose.mulVec d.ofLp) = 0

/-- Linearized equality feasibility is equivalent to the vector equation `c + Aᵀ d = 0`. -/
theorem stageFeasible_iff {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    stageFeasible c A d ↔
      c + WithLp.toLp 2 (A.transpose.mulVec d.ofLp) = 0 := Iff.rfl

/-- The equality-constrained SQP subproblem with quadratic model from `g` and `B`, equality
residual `c + Aᵀ d`, and an empty inequality block. -/
def stageSubproblem {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ) :
    WilsonHanPowellSubproblem n m 0 where
  B := B
  g := g.ofLp
  Aeq := A.transpose
  ceq := c.ofLp
  Aineq := 0
  cineq := 0

/-- The bundled subproblem objective at the coordinates of `d` is the Euclidean quadratic model
`gᵀ d + (1 / 2) dᵀ B d`. -/
theorem stageSubproblem_objective_eq {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    (stageSubproblem g B c A).objective d.ofLp =
      stageObjective g B d := rfl

/-- The coordinates of `d` belong to the feasible set exactly when `c + Aᵀ d = 0`.
The inequality block has no coordinates. -/
theorem mem_stageSubproblem_feasibleSet_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    d.ofLp ∈ (stageSubproblem g B c A).feasibleSet ↔
      stageFeasible c A d := by
  simp only [WilsonHanPowellSubproblem.mem_feasibleSet_iff, stageSubproblem,
    IsEmpty.forall_iff, and_true, stageFeasible]
  constructor
  · intro h
    ext i
    simpa [add_comm] using congrArg (fun x : Fin m → ℝ ↦ x i) h
  · intro h
    ext i
    simpa [add_comm] using congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) h

/-- A Euclidean search direction solves the equality-constrained quadratic subproblem
determined by the gradient `g`, Hessian approximation `B`, constraint value `c`, and Jacobian `A`. -/
def IsStageSearchDirection {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  (stageSubproblem g B c A).IsSolution d.ofLp

/-- A Euclidean search direction is characterized by optimality of its coordinates in the
bundled equality-constrained subproblem. -/
theorem isStageSearchDirection_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    IsStageSearchDirection g B c A d ↔
      (stageSubproblem g B c A).IsSolution d.ofLp := Iff.rfl

/-- The Gram matrix `Aᵀ * A` used in the normal equations for the multiplier update. -/
def normalMatrix {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A.transpose * A

/-- The normal matrix is the product of the transposed constraint Jacobian with the Jacobian. -/
theorem normalMatrix_eq {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) :
    normalMatrix A = A.transpose * A := rfl

/-- The multiplier update `-((Aᵀ * A)⁻¹ * (Aᵀ * g))`, using the constraint gradients in the
columns of `A` and the objective gradient `g` at the same iterate. -/
def multiplierUpdate {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (-(((normalMatrix A)⁻¹).mulVec (A.transpose.mulVec g.ofLp)))

/-- The multiplier update is the negative action of the normal-matrix inverse on `Aᵀ * g`. -/
theorem multiplierUpdate_eq {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    multiplierUpdate A g =
      WithLp.toLp 2
        (-(((normalMatrix A)⁻¹).mulVec (A.transpose.mulVec g.ofLp))) := rfl

/-- The quasi-Newton displacement `s = α • d` at step size `α`. -/
def stepVector {n : ℕ}
    (d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  α • d

/-- The displacement is the direction scaled by the step size. -/
theorem stepVector_eq {n : ℕ}
    (d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    stepVector d α = α • d := rfl

/-- The quasi-Newton gradient difference `∇ₓ L(xNext, λ) - ∇ₓ L(x, λ)` at a fixed multiplier. -/
def gradientDifference {n m : ℕ}
    (lagrangianGradient :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  lagrangianGradient xNext lam - lagrangianGradient x lam

/-- The gradient difference subtracts the current primal Lagrangian gradient from the next one
at the same multiplier. -/
theorem gradientDifference_eq {n m : ℕ}
    (lagrangianGradient :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    gradientDifference lagrangianGradient x xNext lam =
      lagrangianGradient xNext lam - lagrangianGradient x lam := rfl

end ReasLib.Optimization.WilsonHanPowell
