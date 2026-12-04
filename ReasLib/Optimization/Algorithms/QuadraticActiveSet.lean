/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.Trajectory
public import ReasLib.Optimization.Problems.QuadraticProgram
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs

/-!
# The active-set method for quadratic programs

The working-set subproblem minimizes the quadratic change in the objective
over directions tangent to the equality constraints and working inequalities.
A zero direction gives a multiplier test. The method stops when all working
inequality multipliers are nonnegative, and otherwise drops an inequality with
minimal negative multiplier while keeping the current iterate.

A nonzero direction takes the largest feasible step up to one. A full step keeps
the working set, and a partial step adds a newly tight inequality.
`QuadraticProgram.ActiveSetRun` records these rules for a feasible trajectory.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

@[expose] public section

open Matrix ReasLib.Optimization

noncomputable section

namespace QuadraticProgram

variable {n me mi : ℕ}

/-- The active inequality set `I(x)` of `P` consists of the inequality indices where
`Aineq x = bineq`. -/
def activeSet (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin mi) :=
  Finset.univ.filter fun i ↦ (P.Aineq.mulVec x) i = P.bineq i

/-- Membership in `P.activeSet x` means that the `i`-th inequality constraint is active at `x`. -/
theorem mem_activeSet_iff (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n)) (i : Fin mi) :
    i ∈ P.activeSet x ↔ (P.Aineq.mulVec x) i = P.bineq i := by
  simp [activeSet]

/-- The working-set feasible directions are the directions `d` satisfying the equality
constraints and the inequality constraints in the supplied working set as equalities. -/
def workingSetFeasibleDirections
    (P : QuadraticProgram n me mi) (workingSet : Finset (Fin mi)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {d | P.Aeq.mulVec d = 0 ∧ ∀ i ∈ workingSet, (P.Aineq.mulVec d) i = 0}

/-- A direction belongs to the working-set domain exactly when its equality rows and its
working inequality rows all have zero slope. -/
theorem mem_workingSetFeasibleDirections_iff
    (P : QuadraticProgram n me mi) (workingSet : Finset (Fin mi))
    (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ P.workingSetFeasibleDirections workingSet ↔
      P.Aeq.mulVec d = 0 ∧ ∀ i ∈ workingSet, (P.Aineq.mulVec d) i = 0 :=
  Iff.rfl

/-- The working-set subproblem objective at `x` is
`d ↦ (G x + g)ᵀ d + (1 / 2) dᵀ G d`. -/
def workingSetSubproblemObjective
    (P : QuadraticProgram n me mi) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct (P.G.mulVec x) d + dotProduct P.g d +
    (1 / 2 : ℝ) * dotProduct d (P.G.mulVec d)

/-- `IsMinOn` compares the subproblem objective at `d` with its value at every direction
in the supplied working-set domain, independently of whether `d` belongs to that domain. -/
def solvesWorkingSetSubproblem
    (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n))
    (workingSet : Finset (Fin mi)) (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn (P.workingSetSubproblemObjective x) (P.workingSetFeasibleDirections workingSet) d

/-- Unfolding `solvesWorkingSetSubproblem` shows that it is exactly an `IsMinOn` statement for
the working-set subproblem objective and feasible-direction set. -/
theorem solvesWorkingSetSubproblem_iff
    (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n))
    (workingSet : Finset (Fin mi)) (d : EuclideanSpace ℝ (Fin n)) :
    P.solvesWorkingSetSubproblem x workingSet d ↔
      IsMinOn
        (P.workingSetSubproblemObjective x)
        (P.workingSetFeasibleDirections workingSet)
        d :=
  Iff.rfl

/-- A scalar `α` is an active-set step size at `(x, d)` when `0 < α ≤ 1`, the trial point
`x + α • d` is feasible, and every trial point with step in `(α, 1]` is infeasible. -/
def isActiveSetStepSize
    (P : QuadraticProgram n me mi) (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop :=
  α ∈ Set.Ioc (0 : ℝ) 1 ∧
    x + α • d ∈ P.feasibleSet ∧
    ∀ β : ℝ, β ∈ Set.Ioc α 1 → x + β • d ∉ P.feasibleSet

/-- The step-size predicate expresses positivity, feasibility, and maximality up to one. -/
theorem isActiveSetStepSize_iff
    (P : QuadraticProgram n me mi) (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    P.isActiveSetStepSize x d α ↔
      α ∈ Set.Ioc (0 : ℝ) 1 ∧
        x + α • d ∈ P.feasibleSet ∧
        ∀ β : ℝ, β ∈ Set.Ioc α 1 → x + β • d ∉ P.feasibleSet :=
  Iff.rfl

/-- A leaving index is a working inequality with a strictly negative multiplier that is
minimal among the working inequality multipliers. Equality rows are implicit in the working set. -/
def IsNegativeWorkingSetMinimizer
    (workingSet : Finset (Fin mi)) (ineqMultiplier : EuclideanSpace ℝ (Fin mi))
    (leaving : Fin mi) : Prop :=
  leaving ∈ workingSet ∧
    ineqMultiplier leaving < 0 ∧
    ∀ i : Fin mi, i ∈ workingSet → ineqMultiplier leaving ≤ ineqMultiplier i

/-- A negative working-set minimum is characterized by membership, strict negativity, and
comparison with every working inequality multiplier. -/
theorem isNegativeWorkingSetMinimizer_iff
    (workingSet : Finset (Fin mi)) (ineqMultiplier : EuclideanSpace ℝ (Fin mi))
    (leaving : Fin mi) :
    IsNegativeWorkingSetMinimizer workingSet ineqMultiplier leaving ↔
      leaving ∈ workingSet ∧
        ineqMultiplier leaving < 0 ∧
        ∀ i : Fin mi, i ∈ workingSet → ineqMultiplier leaving ≤ ineqMultiplier i :=
  Iff.rfl

/-- A zero-direction drop keeps the iterate fixed and erases a working inequality whose
multiplier is a negative minimum on the old working set. -/
structure ZeroDirectionDropState
    (workingSet workingSetNext : Finset (Fin mi))
    (x xNext : EuclideanSpace ℝ (Fin n)) (ineqMultiplier : EuclideanSpace ℝ (Fin mi))
    (leaving : Fin mi) : Prop where
  /-- The leaving inequality has a negative minimum multiplier on the old working set. -/
  leaving_rule : IsNegativeWorkingSetMinimizer workingSet ineqMultiplier leaving
  /-- A drop leaves the iterate fixed. -/
  iterate_eq : xNext = x
  /-- The new working set erases the leaving inequality. -/
  workingSet_eq : workingSetNext = workingSet.erase leaving

namespace ZeroDirectionDropState

/-- The index selected by a zero-direction drop belongs to the old working set. -/
theorem leaving_mem
    {workingSet workingSetNext : Finset (Fin mi)}
    {x xNext : EuclideanSpace ℝ (Fin n)} {ineqMultiplier : EuclideanSpace ℝ (Fin mi)}
    {leaving : Fin mi}
    (hdrop : ZeroDirectionDropState workingSet workingSetNext x xNext ineqMultiplier leaving) :
    leaving ∈ workingSet :=
  hdrop.leaving_rule.1

/-- The multiplier of the inequality selected by a zero-direction drop is strictly negative. -/
theorem multiplier_neg
    {workingSet workingSetNext : Finset (Fin mi)}
    {x xNext : EuclideanSpace ℝ (Fin n)} {ineqMultiplier : EuclideanSpace ℝ (Fin mi)}
    {leaving : Fin mi}
    (hdrop : ZeroDirectionDropState workingSet workingSetNext x xNext ineqMultiplier leaving) :
    ineqMultiplier leaving < 0 :=
  hdrop.leaving_rule.2.1

end ZeroDirectionDropState

/-- A partial-step entry inserts an inequality outside the old working set whose row is
tight at the new iterate. -/
structure PartialStepConstraintEntry
    (P : QuadraticProgram n me mi)
    (workingSet workingSetNext : Finset (Fin mi))
    (xNext : EuclideanSpace ℝ (Fin n)) (entering : Fin mi) : Prop where
  /-- The entering inequality is outside the old working set. -/
  entering_not_mem : entering ∉ workingSet
  /-- The entering row is tight at the new iterate. -/
  becomes_active : (P.Aineq.mulVec xNext) entering = P.bineq entering
  /-- The new working set inserts the entering inequality. -/
  workingSet_eq : workingSetNext = insert entering workingSet

/-- The state of an active-set run along `x` records working inequality sets, directions, step sizes,
multipliers, and entering and leaving indices. The sequence starts at `x1` with the tight inequality
indices and every iterate is feasible. Equality rows are implicit in the working sets. Each direction
satisfies the quadratic subproblem comparison. At a zero direction, the working multipliers are
nonnegative or a negative minimum selects an inequality to drop without moving the iterate.
A nonzero direction takes a maximal feasible step capped at one. A full step retains the working
set, and a partial step inserts a newly tight inequality. -/
structure ActiveSetRun (P : QuadraticProgram n me mi) (x1 : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) where
  /-- The working inequality indices at each stage. -/
  workingSet : ℕ → Finset (Fin mi)
  /-- The working-set subproblem direction at each stage. -/
  direction : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The step sizes recorded by the run. -/
  stepSize : ℕ → ℝ
  /-- The equality multipliers at each stage. -/
  eqMultiplier : ℕ → EuclideanSpace ℝ (Fin me)
  /-- The inequality multipliers at each stage. -/
  ineqMultiplier : ℕ → EuclideanSpace ℝ (Fin mi)
  /-- The recorded entering inequality index at each stage. -/
  enteringIndex : ℕ → Fin mi
  /-- The recorded leaving inequality index at each stage. -/
  leavingIndex : ℕ → Fin mi
  /-- The stage-zero iterate is the prescribed initial point. -/
  x_initial : x 0 = x1
  /-- The initial working inequality indices are exactly the tight inequalities. -/
  workingSet_initial : workingSet 0 = P.activeSet x1
  /-- Every iterate belongs to the feasible set of the quadratic program. -/
  feasible : ∀ k : ℕ, x k ∈ P.feasibleSet
  /-- At each stage, the recorded direction satisfies the working-set subproblem comparison. -/
  subproblem_solution :
    ∀ k : ℕ, P.solvesWorkingSetSubproblem (x k) (workingSet k) (direction k)
  /-- At a zero direction, the constraint multipliers represent the objective gradient. -/
  zeroDirection_stationarity :
    ∀ k : ℕ, direction k = 0 →
      P.G.mulVec (x k) + P.g =
        P.Aeqᵀ *ᵥ eqMultiplier k + P.Aineqᵀ *ᵥ ineqMultiplier k
  /-- At a zero direction, every multiplier outside the working set vanishes. -/
  zeroDirection_inactiveMultiplier :
    ∀ k : ℕ, direction k = 0 →
      ∀ i : Fin mi, i ∉ workingSet k → ineqMultiplier k i = 0
  /-- At a zero direction, the working multipliers are nonnegative or a working inequality is dropped. -/
  zeroDirection_branch :
    ∀ k : ℕ, direction k = 0 →
      (∀ i : Fin mi, i ∈ workingSet k → 0 ≤ ineqMultiplier k i) ∨
        ZeroDirectionDropState
          (workingSet k)
          (workingSet (k + 1))
          (x k)
          (x (k + 1))
          (ineqMultiplier k)
          (leavingIndex k)
  /-- A nonzero direction uses a positive maximal feasible step capped at one. -/
  nonzeroDirection_stepSize :
    ∀ k : ℕ, direction k ≠ 0 →
      P.isActiveSetStepSize (x k) (direction k) (stepSize k)
  /-- For a nonzero direction, the next iterate adds the scaled direction to the current iterate. -/
  nonzeroDirection_update :
    ∀ k : ℕ, direction k ≠ 0 →
      x (k + 1) = x k + stepSize k • direction k
  /-- A full step along a nonzero direction preserves the working set. -/
  fullStep_workingSet :
    ∀ k : ℕ, direction k ≠ 0 →
      stepSize k = 1 → workingSet (k + 1) = workingSet k
  /-- A partial step along a nonzero direction inserts an inequality tight at the new iterate. -/
  partialStep_entersConstraint :
    ∀ k : ℕ, direction k ≠ 0 → stepSize k < 1 →
      PartialStepConstraintEntry
        P
        (workingSet k)
        (workingSet (k + 1))
        (x (k + 1))
        (enteringIndex k)

/-- A callable active-set run for the quadratic program `P` from the initial point `x1`.
Evaluating it at a natural stage returns the corresponding feasible iterate. -/
abbrev ActiveSetMethod (P : QuadraticProgram n me mi) (x1 : EuclideanSpace ℝ (Fin n)) : Type :=
  TrajectoryWithState (ActiveSetRun P x1)

/-- Regard an explicit active-set run as a callable method with the same stage data and laws. -/
def ActiveSetRun.toMethod
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (run : ActiveSetRun P x1 x) : ActiveSetMethod P x1 :=
  TrajectoryWithState.mk x run

namespace ActiveSetMethod

variable {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}

/-- Construct an active-set method from its stage sequences and their initialization,
feasibility, subproblem, and branch laws. -/
def mk
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (workingSet : ℕ → Finset (Fin mi))
    (direction : ℕ → EuclideanSpace ℝ (Fin n))
    (stepSize : ℕ → ℝ)
    (eqMultiplier : ℕ → EuclideanSpace ℝ (Fin me))
    (ineqMultiplier : ℕ → EuclideanSpace ℝ (Fin mi))
    (enteringIndex : ℕ → Fin mi)
    (leavingIndex : ℕ → Fin mi)
    (x_initial : x 0 = x1)
    (workingSet_initial : workingSet 0 = P.activeSet x1)
    (feasible : ∀ k : ℕ, x k ∈ P.feasibleSet)
    (subproblem_solution :
      ∀ k : ℕ, P.solvesWorkingSetSubproblem (x k) (workingSet k) (direction k))
    (zeroDirection_stationarity :
      ∀ k : ℕ, direction k = 0 →
        P.G.mulVec (x k) + P.g =
          P.Aeqᵀ *ᵥ eqMultiplier k + P.Aineqᵀ *ᵥ ineqMultiplier k)
    (zeroDirection_inactiveMultiplier :
      ∀ k : ℕ, direction k = 0 →
        ∀ i : Fin mi, i ∉ workingSet k → ineqMultiplier k i = 0)
    (zeroDirection_branch :
      ∀ k : ℕ, direction k = 0 →
        (∀ i : Fin mi, i ∈ workingSet k → 0 ≤ ineqMultiplier k i) ∨
          ZeroDirectionDropState
            (workingSet k)
            (workingSet (k + 1))
            (x k)
            (x (k + 1))
            (ineqMultiplier k)
            (leavingIndex k))
    (nonzeroDirection_stepSize :
      ∀ k : ℕ, direction k ≠ 0 →
        P.isActiveSetStepSize (x k) (direction k) (stepSize k))
    (nonzeroDirection_update :
      ∀ k : ℕ, direction k ≠ 0 →
        x (k + 1) = x k + stepSize k • direction k)
    (fullStep_workingSet :
      ∀ k : ℕ, direction k ≠ 0 →
        stepSize k = 1 → workingSet (k + 1) = workingSet k)
    (partialStep_entersConstraint :
      ∀ k : ℕ, direction k ≠ 0 → stepSize k < 1 →
        PartialStepConstraintEntry
          P
          (workingSet k)
          (workingSet (k + 1))
          (x (k + 1))
          (enteringIndex k)) :
    ActiveSetMethod P x1 :=
  (ActiveSetRun.mk (x := x) workingSet direction stepSize eqMultiplier ineqMultiplier
    enteringIndex leavingIndex x_initial workingSet_initial feasible subproblem_solution
    zeroDirection_stationarity zeroDirection_inactiveMultiplier zeroDirection_branch
    nonzeroDirection_stepSize nonzeroDirection_update fullStep_workingSet
    partialStep_entersConstraint).toMethod

/-- The iterate sequence of the active-set run. -/
def x (A : ActiveSetMethod P x1) : ℕ → EuclideanSpace ℝ (Fin n) :=
  TrajectoryWithState.iterates A

/-- The working inequality indices at each stage. -/
def workingSet (A : ActiveSetMethod P x1) : ℕ → Finset (Fin mi) :=
  ActiveSetRun.workingSet (TrajectoryWithState.state A)

/-- The working-set subproblem direction at each stage. -/
def direction (A : ActiveSetMethod P x1) : ℕ → EuclideanSpace ℝ (Fin n) :=
  ActiveSetRun.direction (TrajectoryWithState.state A)

/-- The step sizes recorded by the run. -/
def stepSize (A : ActiveSetMethod P x1) : ℕ → ℝ :=
  ActiveSetRun.stepSize (TrajectoryWithState.state A)

/-- The equality multipliers at each stage. -/
def eqMultiplier (A : ActiveSetMethod P x1) : ℕ → EuclideanSpace ℝ (Fin me) :=
  ActiveSetRun.eqMultiplier (TrajectoryWithState.state A)

/-- The inequality multipliers at each stage. -/
def ineqMultiplier (A : ActiveSetMethod P x1) : ℕ → EuclideanSpace ℝ (Fin mi) :=
  ActiveSetRun.ineqMultiplier (TrajectoryWithState.state A)

/-- The recorded entering inequality index at each stage. -/
def enteringIndex (A : ActiveSetMethod P x1) : ℕ → Fin mi :=
  ActiveSetRun.enteringIndex (TrajectoryWithState.state A)

/-- The recorded leaving inequality index at each stage. -/
def leavingIndex (A : ActiveSetMethod P x1) : ℕ → Fin mi :=
  ActiveSetRun.leavingIndex (TrajectoryWithState.state A)

/-- The stage-zero iterate is the prescribed initial point. -/
theorem x_initial (A : ActiveSetMethod P x1) : A.x 0 = x1 :=
  ActiveSetRun.x_initial (TrajectoryWithState.state A)

/-- The initial working inequality indices are exactly the tight inequalities. -/
theorem workingSet_initial (A : ActiveSetMethod P x1) : A.workingSet 0 = P.activeSet x1 :=
  ActiveSetRun.workingSet_initial (TrajectoryWithState.state A)

/-- Every iterate belongs to the feasible set of the quadratic program. -/
theorem feasible (A : ActiveSetMethod P x1) : ∀ k : ℕ, A.x k ∈ P.feasibleSet :=
  ActiveSetRun.feasible (TrajectoryWithState.state A)

/-- At each stage, the recorded direction satisfies the working-set subproblem comparison. -/
theorem subproblem_solution (A : ActiveSetMethod P x1) :
    ∀ k : ℕ, P.solvesWorkingSetSubproblem (A.x k) (A.workingSet k) (A.direction k) :=
  ActiveSetRun.subproblem_solution (TrajectoryWithState.state A)

/-- At a zero direction, the constraint multipliers represent the objective gradient. -/
theorem zeroDirection_stationarity (A : ActiveSetMethod P x1) :
    ∀ k : ℕ, A.direction k = 0 →
      P.G.mulVec (A.x k) + P.g =
        P.Aeqᵀ *ᵥ A.eqMultiplier k + P.Aineqᵀ *ᵥ A.ineqMultiplier k :=
  ActiveSetRun.zeroDirection_stationarity (TrajectoryWithState.state A)

/-- At a zero direction, every multiplier outside the working set vanishes. -/
theorem zeroDirection_inactiveMultiplier (A : ActiveSetMethod P x1) :
    ∀ k : ℕ, A.direction k = 0 →
      ∀ i : Fin mi, i ∉ A.workingSet k → A.ineqMultiplier k i = 0 :=
  ActiveSetRun.zeroDirection_inactiveMultiplier (TrajectoryWithState.state A)

/-- At a zero direction, the working multipliers are nonnegative or a working inequality is dropped. -/
theorem zeroDirection_branch (A : ActiveSetMethod P x1) :
    ∀ k : ℕ, A.direction k = 0 →
      (∀ i : Fin mi, i ∈ A.workingSet k → 0 ≤ A.ineqMultiplier k i) ∨
        ZeroDirectionDropState
          (A.workingSet k)
          (A.workingSet (k + 1))
          (A.x k)
          (A.x (k + 1))
          (A.ineqMultiplier k)
          (A.leavingIndex k) :=
  ActiveSetRun.zeroDirection_branch (TrajectoryWithState.state A)

/-- A nonzero direction uses a positive maximal feasible step capped at one. -/
theorem nonzeroDirection_stepSize (A : ActiveSetMethod P x1) :
    ∀ k : ℕ, A.direction k ≠ 0 →
      P.isActiveSetStepSize (A.x k) (A.direction k) (A.stepSize k) :=
  ActiveSetRun.nonzeroDirection_stepSize (TrajectoryWithState.state A)

/-- For a nonzero direction, the next iterate adds the scaled direction to the current iterate. -/
theorem nonzeroDirection_update (A : ActiveSetMethod P x1) :
    ∀ k : ℕ, A.direction k ≠ 0 →
      A.x (k + 1) = A.x k + A.stepSize k • A.direction k :=
  ActiveSetRun.nonzeroDirection_update (TrajectoryWithState.state A)

/-- A full step along a nonzero direction preserves the working set. -/
theorem fullStep_workingSet (A : ActiveSetMethod P x1) :
    ∀ k : ℕ, A.direction k ≠ 0 →
      A.stepSize k = 1 → A.workingSet (k + 1) = A.workingSet k :=
  ActiveSetRun.fullStep_workingSet (TrajectoryWithState.state A)

/-- A partial step along a nonzero direction inserts an inequality tight at the new iterate. -/
theorem partialStep_entersConstraint (A : ActiveSetMethod P x1) :
    ∀ k : ℕ, A.direction k ≠ 0 → A.stepSize k < 1 →
      PartialStepConstraintEntry
        P
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.x (k + 1))
        (A.enteringIndex k) :=
  ActiveSetRun.partialStep_entersConstraint (TrajectoryWithState.state A)

end ActiveSetMethod

/-- Evaluating an active-set method as a function returns its iterate sequence. -/
theorem ActiveSetMethod.coe_apply
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod P x1) (k : ℕ) :
    A k = A.x k :=
  rfl

/-- The initial point is feasible by stage-zero feasibility and the initial iterate equation. -/
theorem ActiveSetMethod.x1_mem_feasibleSet
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod P x1) :
    x1 ∈ P.feasibleSet := by
  simpa [A.x_initial] using A.feasible 0

/-- The algorithm terminates at stage `k` exactly when the working-set subproblem returns
`direction k = 0` and the working-set inequality multipliers are all nonnegative. -/
def ActiveSetMethod.terminatedAt
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod P x1) (k : ℕ) : Prop :=
  A.direction k = 0 ∧ ∀ i : Fin mi, i ∈ A.workingSet k → 0 ≤ A.ineqMultiplier k i

/-- Unfolding `terminatedAt` gives the zero-direction and nonnegative-multiplier stopping test. -/
theorem ActiveSetMethod.terminatedAt_iff
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod P x1) (k : ℕ) :
    A.terminatedAt k ↔
      A.direction k = 0 ∧
        ∀ i : Fin mi, i ∈ A.workingSet k → 0 ≤ A.ineqMultiplier k i :=
  Iff.rfl

/-- At a zero direction, the stopping test holds or the run drops a working inequality. -/
theorem ActiveSetMethod.zeroDirectionStopsOrDrops
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod P x1) {k : ℕ}
    (hzero : A.direction k = 0) :
    A.terminatedAt k ∨
      ZeroDirectionDropState
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.x k)
        (A.x (k + 1))
        (A.ineqMultiplier k)
        (A.leavingIndex k) := by
  rcases A.zeroDirection_branch k hzero with hterm | hdrop
  · exact Or.inl ⟨hzero, hterm⟩
  · exact Or.inr hdrop

/-- On a nonzero-direction stage, the active-set method uses a maximal feasible step and
updates the iterate by `x (k + 1) = x k + stepSize k • direction k`. -/
theorem ActiveSetMethod.nonzeroDirectionSpec
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod P x1) {k : ℕ}
    (hdir : A.direction k ≠ 0) :
    P.isActiveSetStepSize (A.x k) (A.direction k) (A.stepSize k) ∧
      A.x (k + 1) = A.x k + A.stepSize k • A.direction k :=
  ⟨A.nonzeroDirection_stepSize k hdir, A.nonzeroDirection_update k hdir⟩

end QuadraticProgram

end

end
