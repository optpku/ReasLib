/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import ReasLib.Optimization.Constraints.MixedAugmentedLagrangian
public import ReasLib.Optimization.Optimality.ApproximateMinimizer

/-!
# The augmented Lagrangian method for mixed constraints

`AugmentedLagrangianMethod` records primal iterates, multipliers, and
positive coordinatewise penalties for a problem with equality and
inequality constraints. At each stage the next primal iterate
approximately minimizes the current augmented Lagrangian. The signed
residual determines the stopping test through its supremum norm and
controls the multiplier and coordinatewise penalty updates.

The run predicates express finite termination and the alternative
that the original objective falls below every real threshold
frequently along the trajectory.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

noncomputable section

open ReasLib.Optimization.Constraints (MixedConstraintProblem)

variable {n m : ℕ}

/-- A one-based augmented Lagrangian run for a mixed constraint problem records a nonnegative
tolerance, an initial point, initial multipliers nonnegative on the inequality block,
and an initial penalty vector. The primal, multiplier, and penalty trajectories start at
these values, with strictly positive penalty coordinates at each stage k ≥ 1.

The next iterate at each such stage approximately minimizes the augmented Lagrangian
formed from the current multipliers and penalties. The ℓ∞ norm of its signed residual
is at most the tolerance, or both transition laws hold. In the update branch, each penalty
stays fixed if the absolute coordinate violation is at most one quarter of its previous value, and
otherwise becomes the maximum of ten times the current penalty and k². Multipliers are
updated by subtracting the current coordinate penalty times the constraint value at the next
iterate and projecting the inequality coordinates onto the nonnegative reals. -/
structure AugmentedLagrangianMethod (n m : ℕ) where
  problem : MixedConstraintProblem n m
  tolerance : ℝ
  toleranceNonneg : 0 ≤ tolerance
  initialPoint : EuclideanSpace ℝ (Fin n)
  initialMultiplier : EuclideanSpace ℝ (Fin m)
  initialMultiplier_nonneg :
    ∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ initialMultiplier i
  initialPenaltyParameter : EuclideanSpace ℝ (Fin m)
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  multiplier : ℕ → EuclideanSpace ℝ (Fin m)
  penaltyParameter : ℕ → EuclideanSpace ℝ (Fin m)
  penaltyParameterPos : ∀ k, 1 ≤ k → ∀ i : Fin m, 0 < penaltyParameter k i
  iterate_one : iterate 1 = initialPoint
  multiplier_one : multiplier 1 = initialMultiplier
  penaltyParameter_one : penaltyParameter 1 = initialPenaltyParameter
  approximateMinimizer_spec :
    ∀ k, 1 ≤ k →
      (problem.augmentedLagrangian
        (multiplier k)
        (penaltyParameter k)).IsApproximateMinimizer
          (iterate (k + 1))
  stop_or_step : ∀ k, 1 ≤ k →
    problem.linftyConstraintViolation (iterate (k + 1)) ≤ tolerance ∨
      (∀ i : Fin m,
        penaltyParameter (k + 1) i =
          if problem.penaltyUpdateTest (iterate k) (iterate (k + 1)) i then
            penaltyParameter k i
          else
            max (10 * penaltyParameter k i) ((k : ℝ) ^ (2 : ℕ))) ∧
        multiplier (k + 1) =
          problem.multiplierUpdate
            (multiplier k)
            (penaltyParameter k)
            (iterate (k + 1))

namespace AugmentedLagrangianMethod

open Filter

/-- Forget the trajectories and stage laws of a run, retaining its mixed constraint problem. -/
def toProblem (method : AugmentedLagrangianMethod n m) : MixedConstraintProblem n m :=
  method.problem

/-- The initial penalty vector is positive componentwise because it is the stage-1 penalty
vector. -/
theorem initialPenaltyParameterPos
    (method : AugmentedLagrangianMethod n m) (i : Fin m) :
    0 < method.initialPenaltyParameter i := by
  simpa [method.penaltyParameter_one] using method.penaltyParameterPos 1 le_rfl i

/-- The stage-k objective is the mixed augmented Lagrangian formed from the recorded
problem, multipliers, and penalty vector at stage k. -/
def stageObjective (method : AugmentedLagrangianMethod n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  method.problem.augmentedLagrangian
    (method.multiplier k)
    (method.penaltyParameter k)

/-- Evaluating the stage-k objective at x gives the mixed augmented Lagrangian evaluated at
x with the stage-k multipliers and penalty vector. -/
theorem stageObjective_apply
    (method : AugmentedLagrangianMethod n m) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    method.stageObjective k x =
      method.problem.augmentedLagrangian
        (method.multiplier k)
        (method.penaltyParameter k)
        x :=
  rfl

/-- The stage-k coordinate test compares the absolute signed residuals at the current and
next iterates with the factor one quarter. -/
def penaltyUpdateTestAt
    (method : AugmentedLagrangianMethod n m) (k : ℕ) (i : Fin m) : Bool :=
  method.problem.penaltyUpdateTest (method.iterate k) (method.iterate (k + 1)) i

/-- The stage-k coordinate condition holds when the absolute signed residual at the next
iterate is at most one quarter of the corresponding value at the current iterate. -/
def penaltyUpdateConditionAt
    (method : AugmentedLagrangianMethod n m) (k : ℕ) (i : Fin m) : Prop :=
  |(method.problem.constraintViolation (method.iterate (k + 1))) i| ≤
    (1 / 4 : ℝ) * |(method.problem.constraintViolation (method.iterate k)) i|

/-- Stage k terminates when the ℓ∞ norm of the signed residual at the next iterate is at
most the tolerance. -/
def terminatedAt (method : AugmentedLagrangianMethod n m) (k : ℕ) : Prop :=
  method.problem.linftyConstraintViolation (method.iterate (k + 1)) ≤ method.tolerance

/-- Stage k terminates exactly when the ℓ∞ norm of the signed residual at the next iterate
is at most the tolerance. -/
theorem terminatedAt_iff (method : AugmentedLagrangianMethod n m) (k : ℕ) :
    terminatedAt method k ↔
      method.problem.linftyConstraintViolation (method.iterate (k + 1)) ≤ method.tolerance :=
  Iff.rfl

/-- The Boolean coordinate test returns true exactly when the stage-k coordinate condition
holds. -/
theorem penaltyUpdateTestAt_eq_true_iff
    (method : AugmentedLagrangianMethod n m) (k : ℕ) (i : Fin m) :
    method.penaltyUpdateTestAt k i = true ↔ method.penaltyUpdateConditionAt k i := by
  simpa [penaltyUpdateTestAt, penaltyUpdateConditionAt] using
    method.problem.penaltyUpdateTest_eq_true_iff (method.iterate k) (method.iterate (k + 1)) i

/-- At each stage k ≥ 1, the recorded next iterate approximately minimizes the augmented
Lagrangian formed from the current stage parameters. -/
theorem approximateMinimizer_at_nextIterate
    (method : AugmentedLagrangianMethod n m) {k : ℕ} (hk : 1 ≤ k) :
    (method.stageObjective k).IsApproximateMinimizer (method.iterate (k + 1)) := by
  simpa [stageObjective] using method.approximateMinimizer_spec k hk

/-- At a nonterminating stage k ≥ 1, each penalty stays fixed if its coordinate test
passes and otherwise becomes the maximum of ten times its current value and k². -/
theorem penaltyParameter_update_eq
    (method : AugmentedLagrangianMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hstop : ¬ terminatedAt method k) :
    ∀ i : Fin m,
      method.penaltyParameter (k + 1) i =
        if penaltyUpdateTestAt method k i then
          method.penaltyParameter k i
        else
          max (10 * method.penaltyParameter k i) ((k : ℝ) ^ (2 : ℕ)) := by
  rcases method.stop_or_step k hk with hterm | hstep
  · exact (hstop hterm).elim
  · exact hstep.1

/-- At a nonterminating stage `k ≥ 1`, a coordinate satisfying the penalty update
condition retains its current penalty. -/
theorem penaltyParameter_update_of_condition
    (method : AugmentedLagrangianMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hstop : ¬ terminatedAt method k) (i : Fin m)
    (htest : penaltyUpdateConditionAt method k i) :
    method.penaltyParameter (k + 1) i = method.penaltyParameter k i := by
  have htest' : penaltyUpdateTestAt method k i = true :=
    (method.penaltyUpdateTestAt_eq_true_iff k i).2 htest
  simp [method.penaltyParameter_update_eq hk hstop i, htest']

/-- At a nonterminating stage `k ≥ 1`, if the penalty update condition fails on a
coordinate, its next penalty is the maximum of ten times its current penalty and `k²`. -/
theorem penaltyParameter_update_of_not_condition
    (method : AugmentedLagrangianMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hstop : ¬ terminatedAt method k) (i : Fin m)
    (htest : ¬ penaltyUpdateConditionAt method k i) :
    method.penaltyParameter (k + 1) i =
      max (10 * method.penaltyParameter k i) ((k : ℝ) ^ (2 : ℕ)) := by
  cases hbool : penaltyUpdateTestAt method k i with
  | false =>
      simp [method.penaltyParameter_update_eq hk hstop i, hbool]
  | true =>
      exact (htest ((method.penaltyUpdateTestAt_eq_true_iff k i).1 hbool)).elim

/-- At a nonterminating stage k ≥ 1, the next multiplier vector is the mixed multiplier
update at the next iterate using the current multipliers and penalty vector. -/
theorem multiplier_update_eq
    (method : AugmentedLagrangianMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hstop : ¬ terminatedAt method k) :
    method.multiplier (k + 1) =
      method.problem.multiplierUpdate
        (method.multiplier k)
        (method.penaltyParameter k)
        (method.iterate (k + 1)) := by
  rcases method.stop_or_step k hk with hterm | hstep
  · exact (hstop hterm).elim
  · exact hstep.2

/-- An augmented Lagrangian run finitely terminates when some stage `k ≥ 1` passes the
stopping test: the ℓ∞ norm of the signed constraint residual at iterate `k + 1`
is at most the recorded tolerance. -/
def finitelyTerminates (method : AugmentedLagrangianMethod n m) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ method.terminatedAt k

/-- Finite termination is equivalent to the existence of a terminating stage `k ≥ 1`. -/
theorem finitelyTerminates_iff (method : AugmentedLagrangianMethod n m) :
    method.finitelyTerminates ↔ ∃ k : ℕ, 1 ≤ k ∧ method.terminatedAt k :=
  Iff.rfl

/-- The objective value at stage `k` is the original problem objective `f(x_k)` evaluated
at the recorded iterate. -/
def objectiveValueAt (method : AugmentedLagrangianMethod n m) (k : ℕ) : ℝ :=
  method.problem.objective (method.iterate k)

/-- The stage-`k` objective value equals the problem objective evaluated at the recorded
iterate `k`. -/
theorem objectiveValueAt_eq (method : AugmentedLagrangianMethod n m) (k : ℕ) :
    method.objectiveValueAt k = method.problem.objective (method.iterate k) :=
  rfl

/-- The negative-infinite liminf condition on `f(x_k)` means that for every real threshold
`r`, the objective sequence is strictly below `r` frequently along `atTop`. -/
def objectiveFrequentlyBelowEveryReal (method : AugmentedLagrangianMethod n m) : Prop :=
  ∀ r : ℝ, ∃ᶠ k : ℕ in atTop, method.objectiveValueAt k < r

/-- The negative-infinite liminf condition holds exactly when the objective sequence falls
strictly below each real threshold frequently along `atTop`. -/
theorem objectiveFrequentlyBelowEveryReal_iff (method : AugmentedLagrangianMethod n m) :
    method.objectiveFrequentlyBelowEveryReal ↔
      ∀ r : ℝ, ∃ᶠ k : ℕ in atTop, method.objectiveValueAt k < r :=
  Iff.rfl

/-- A recorded method is a run of `problem` with tolerance `ε` when its stored problem
and tolerance equal `problem` and `ε`, respectively. -/
def isRunOf
    (method : AugmentedLagrangianMethod n m) (problem : MixedConstraintProblem n m)
    (ε : ℝ) : Prop :=
  method.problem = problem ∧ method.tolerance = ε

/-- A run matches the supplied problem and tolerance exactly when both corresponding stored
fields equal the supplied parameters. -/
theorem isRunOf_iff
    (method : AugmentedLagrangianMethod n m) (problem : MixedConstraintProblem n m)
    (ε : ℝ) :
    method.isRunOf problem ε ↔ method.problem = problem ∧ method.tolerance = ε :=
  Iff.rfl

/-- A recorded run matches the supplied problem and tolerance and either terminates finitely
or has objective values whose liminf is `-∞`. -/
def finiteTerminationOrObjectiveLiminfBot
    (method : AugmentedLagrangianMethod n m) (problem : MixedConstraintProblem n m)
    (ε : ℝ) : Prop :=
  method.isRunOf problem ε ∧
    (method.finitelyTerminates ∨ method.objectiveFrequentlyBelowEveryReal)

/-- The run-level alternative is equivalent to exact problem and tolerance matching
together with finite termination or frequent occurrence of objective values below every
real threshold. -/
theorem finiteTerminationOrObjectiveLiminfBot_iff
    (method : AugmentedLagrangianMethod n m) (problem : MixedConstraintProblem n m)
    (ε : ℝ) :
    method.finiteTerminationOrObjectiveLiminfBot problem ε ↔
      method.isRunOf problem ε ∧
        (method.finitelyTerminates ∨ method.objectiveFrequentlyBelowEveryReal) :=
  Iff.rfl

end AugmentedLagrangianMethod
