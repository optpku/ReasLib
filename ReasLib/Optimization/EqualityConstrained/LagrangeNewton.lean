/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Lagrange–Newton runs with quartering

A recorded run stops when the merit of the current primal point and
multiplier is at most the tolerance. At a continuing stage, the paired
directions solve the recorded direction equation. Backtracking starts
at step size one and divides by four until the trial merit is at most
`(1 - β * α)` times the current merit. The first accepted step size
updates both the primal point and the multiplier.
-/

@[expose] public section

noncomputable section

/-- The trial step size after exactly `quarteringCount` quarterings from the initial value
`α = 1` is `1 / 4 ^ quarteringCount`. -/
def lagrangeNewtonStepSize (quarteringCount : ℕ) : ℝ :=
  (1 : ℝ) / (4 : ℝ) ^ quarteringCount

/-- The quartered trial step size is `1 / 4 ^ quarteringCount`. -/
theorem lagrangeNewtonStepSize_eq
    (quarteringCount : ℕ) :
    lagrangeNewtonStepSize quarteringCount =
      (1 : ℝ) / (4 : ℝ) ^ quarteringCount := rfl

section

variable {Point Multiplier : Type*}
variable [AddCommGroup Point] [Module ℝ Point]
variable [AddCommGroup Multiplier] [Module ℝ Multiplier]

/-- The trial primal point `x + α • δx` uses the current point `x`, Newton direction `δx`,
and trial step size `α`. -/
def lagrangeNewtonTrialPoint
    (x δx : Point) (α : ℝ) : Point :=
  x + α • δx

/-- The primal trial formula adds the scaled Newton direction to the current point. -/
theorem lagrangeNewtonTrialPoint_eq
    (x δx : Point) (α : ℝ) :
    lagrangeNewtonTrialPoint x δx α = x + α • δx := rfl

/-- The trial multiplier `λ + α • δλ` uses the current multiplier `λ`, Newton multiplier
direction `δλ`, and trial step size `α`. -/
def lagrangeNewtonTrialMultiplier
    (lam δlam : Multiplier) (α : ℝ) : Multiplier :=
  lam + α • δlam

/-- The multiplier trial formula adds the scaled Newton multiplier direction to the current multiplier. -/
theorem lagrangeNewtonTrialMultiplier_eq
    (lam δlam : Multiplier) (α : ℝ) :
    lagrangeNewtonTrialMultiplier lam δlam α = lam + α • δlam := rfl

/-- The trial primal-dual pair gives sufficient decrease when its merit is at most
`(1 - beta * α) * meritFunction x lam`. -/
def lagrangeNewtonSufficientDecrease
    (meritFunction : Point → Multiplier → ℝ) (beta : ℝ)
    (x : Point) (lam : Multiplier)
    (δx : Point) (δlam : Multiplier) (α : ℝ) : Prop :=
  meritFunction
      (lagrangeNewtonTrialPoint x δx α)
      (lagrangeNewtonTrialMultiplier lam δlam α) ≤
    (1 - beta * α) * meritFunction x lam

/-- Sufficient decrease is equivalent to the multiplicative merit bound at the paired trial. -/
theorem lagrangeNewtonSufficientDecrease_iff
    (meritFunction : Point → Multiplier → ℝ) (beta : ℝ)
    (x : Point) (lam : Multiplier)
    (δx : Point) (δlam : Multiplier) (α : ℝ) :
    lagrangeNewtonSufficientDecrease meritFunction beta x lam δx δlam α ↔
      meritFunction
          (lagrangeNewtonTrialPoint x δx α)
          (lagrangeNewtonTrialMultiplier lam δlam α) ≤
        (1 - beta * α) * meritFunction x lam := Iff.rfl

/-- The quartered trial `1 / 4 ^ quarteringCount` is accepted when it satisfies the merit
decrease test and every earlier quartered trial fails that test. -/
def IsLagrangeNewtonAcceptedStep
    (meritFunction : Point → Multiplier → ℝ) (beta : ℝ)
    (x : Point) (lam : Multiplier)
    (δx : Point) (δlam : Multiplier)
    (quarteringCount : ℕ) : Prop :=
  lagrangeNewtonSufficientDecrease
      meritFunction beta x lam δx δlam
      (lagrangeNewtonStepSize quarteringCount) ∧
    ∀ j : ℕ, j < quarteringCount →
      ¬ lagrangeNewtonSufficientDecrease
        meritFunction beta x lam δx δlam
        (lagrangeNewtonStepSize j)

/-- Acceptance is equivalent to sufficient decrease at the given quartering count and its failure
at every smaller count. -/
theorem isLagrangeNewtonAcceptedStep_iff
    (meritFunction : Point → Multiplier → ℝ) (beta : ℝ)
    (x : Point) (lam : Multiplier)
    (δx : Point) (δlam : Multiplier)
    (quarteringCount : ℕ) :
    IsLagrangeNewtonAcceptedStep meritFunction beta x lam δx δlam quarteringCount ↔
      lagrangeNewtonSufficientDecrease
          meritFunction beta x lam δx δlam
          (lagrangeNewtonStepSize quarteringCount) ∧
        ∀ j : ℕ, j < quarteringCount →
          ¬ lagrangeNewtonSufficientDecrease
            meritFunction beta x lam δx δlam
            (lagrangeNewtonStepSize j) := Iff.rfl

/-- The paired update sets the next primal point and multiplier to the trial values at the step
size specified by the recorded quartering count. -/
def lagrangeNewtonStepUpdate
    (iterate : ℕ → Point) (multiplier : ℕ → Multiplier)
    (pointDirection : ℕ → Point)
    (multiplierDirection : ℕ → Multiplier)
    (quarteringCount : ℕ → ℕ) (k : ℕ) : Prop :=
  iterate (k + 1) =
      lagrangeNewtonTrialPoint
        (iterate k)
        (pointDirection k)
        (lagrangeNewtonStepSize (quarteringCount k)) ∧
    multiplier (k + 1) =
      lagrangeNewtonTrialMultiplier
        (multiplier k)
        (multiplierDirection k)
        (lagrangeNewtonStepSize (quarteringCount k))

/-- The paired update holds exactly when both successor values equal the corresponding trials
at the recorded quartered step size. -/
theorem lagrangeNewtonStepUpdate_iff
    (iterate : ℕ → Point) (multiplier : ℕ → Multiplier)
    (pointDirection : ℕ → Point)
    (multiplierDirection : ℕ → Multiplier)
    (quarteringCount : ℕ → ℕ) (k : ℕ) :
    lagrangeNewtonStepUpdate iterate multiplier pointDirection multiplierDirection
        quarteringCount k ↔
      iterate (k + 1) =
          lagrangeNewtonTrialPoint
            (iterate k)
            (pointDirection k)
            (lagrangeNewtonStepSize (quarteringCount k)) ∧
        multiplier (k + 1) =
          lagrangeNewtonTrialMultiplier
            (multiplier k)
            (multiplierDirection k)
            (lagrangeNewtonStepSize (quarteringCount k)) := Iff.rfl

end

section

variable {Point Multiplier : Type*}
variable [AddCommGroup Point] [AddCommGroup Multiplier]

/-- The direction pair `(δx, δlam)` solves the direction equation at stage `k` and current
pair `(x, lam)` when its stagewise residual is zero. -/
def solvesLagrangeNewtonDirectionEquation
    (directionEquation :
      ℕ →
        Point →
        Multiplier →
        Point →
        Multiplier →
        Point × Multiplier)
    (k : ℕ) (x : Point) (lam : Multiplier)
    (δx : Point) (δlam : Multiplier) : Prop :=
  directionEquation k x lam δx δlam = 0

/-- The direction equation holds exactly when the residual of the recorded directions vanishes. -/
theorem solvesLagrangeNewtonDirectionEquation_iff
    (directionEquation :
      ℕ →
        Point →
        Multiplier →
        Point →
        Multiplier →
        Point × Multiplier)
    (k : ℕ) (x : Point) (lam : Multiplier)
    (δx : Point) (δlam : Multiplier) :
    solvesLagrangeNewtonDirectionEquation directionEquation k x lam δx δlam ↔
      directionEquation k x lam δx δlam = 0 := Iff.rfl

end

section

variable {Point Multiplier : Type*}
variable [AddCommGroup Point] [Module ℝ Point]
variable [AddCommGroup Multiplier] [Module ℝ Multiplier]

/-- A recorded Lagrange–Newton run on primal and multiplier real modules, with a merit function
and a stagewise direction residual.

The initial point and multiplier are recorded at index `1`, the line-search parameter satisfies
`0 < beta < 1`, and the tolerance is nonnegative. At each stage `k ≥ 1`, either the merit is at
most the tolerance, or the first quartered trial satisfying sufficient decrease determines both
successor values. When the merit exceeds the tolerance, the Newton directions have zero
residual. The trial step sizes start at `1` and are divided by `4` at each successive trial. -/
structure LagrangeNewtonMethod (Point Multiplier : Type*)
    [AddCommGroup Point] [Module ℝ Point]
    [AddCommGroup Multiplier] [Module ℝ Multiplier] where
  meritFunction : Point → Multiplier → ℝ
  beta : ℝ
  tolerance : ℝ
  initialPoint : Point
  initialMultiplier : Multiplier
  iterate : ℕ → Point
  multiplier : ℕ → Multiplier
  directionEquation :
    ℕ →
      Point →
      Multiplier →
      Point →
      Multiplier →
      Point × Multiplier
  pointDirection : ℕ → Point
  multiplierDirection : ℕ → Multiplier
  quarteringCount : ℕ → ℕ
  beta_mem : beta ∈ Set.Ioo (0 : ℝ) 1
  tolerance_nonneg : 0 ≤ tolerance
  iterate_one : iterate 1 = initialPoint
  multiplier_one : multiplier 1 = initialMultiplier
  directionsSolveEquation
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcontinue : ¬ meritFunction (iterate k) (multiplier k) ≤ tolerance) :
      solvesLagrangeNewtonDirectionEquation
        directionEquation
        k
        (iterate k)
        (multiplier k)
        (pointDirection k)
        (multiplierDirection k)
  stop_or_step
      (k : ℕ)
      (hk : 1 ≤ k) :
      meritFunction (iterate k) (multiplier k) ≤ tolerance ∨
        IsLagrangeNewtonAcceptedStep
          meritFunction beta
          (iterate k) (multiplier k)
          (pointDirection k) (multiplierDirection k)
          (quarteringCount k) ∧
        lagrangeNewtonStepUpdate
          iterate
          multiplier
          pointDirection
          multiplierDirection
          quarteringCount
          k

namespace LagrangeNewtonMethod

/-- The primal iterate sequence `k ↦ x_k` of the recorded run. -/
def primalIterates (method : LagrangeNewtonMethod Point Multiplier) : ℕ → Point :=
  method.iterate

/-- The primal-dual iterate at stage `k` is the pair `(x_k, λ_k)`. -/
def primalDualIterate
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) :
    Point × Multiplier :=
  (method.iterate k, method.multiplier k)

/-- The primal-dual iterate is the pair of the recorded primal point and multiplier. -/
theorem primalDualIterate_eq
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) :
    method.primalDualIterate k = (method.iterate k, method.multiplier k) := rfl

/-- The step size at stage `k` is the initial value `1` quartered `method.quarteringCount k` times. -/
def stepSizeAt
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) : ℝ :=
  lagrangeNewtonStepSize (method.quarteringCount k)

/-- The recorded step size is given by the quartering schedule at the stage count. -/
theorem stepSizeAt_eq
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) :
    method.stepSizeAt k = lagrangeNewtonStepSize (method.quarteringCount k) := rfl

/-- The run meets its stopping test at stage `k` when the merit is at most the tolerance. -/
def terminatedAt
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) : Prop :=
  method.meritFunction (method.iterate k) (method.multiplier k) ≤ method.tolerance

/-- The stopping test is equivalent to the weak merit inequality `P (x_k, λ_k) ≤ ε`. -/
theorem terminatedAt_iff
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) :
    method.terminatedAt k ↔
      method.meritFunction (method.iterate k) (method.multiplier k) ≤ method.tolerance :=
  Iff.rfl

/-- The recorded direction pair solves the stage equation when the corresponding residual of
`method.directionEquation` vanishes. -/
def solvesDirectionEquationAt
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) : Prop :=
  solvesLagrangeNewtonDirectionEquation
    method.directionEquation
    k
    (method.iterate k)
    (method.multiplier k)
    (method.pointDirection k)
    (method.multiplierDirection k)

/-- The recorded directions solve the stage equation exactly when their residual at the current
primal-dual pair is zero. -/
theorem solvesDirectionEquationAt_iff
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) :
    method.solvesDirectionEquationAt k ↔
      solvesLagrangeNewtonDirectionEquation
        method.directionEquation
        k
        (method.iterate k)
        (method.multiplier k)
        (method.pointDirection k)
        (method.multiplierDirection k) := Iff.rfl

/-- The recorded directions and quartering count satisfy the first-acceptance test at stage `k`. -/
def acceptedStepAt
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) : Prop :=
  IsLagrangeNewtonAcceptedStep
    method.meritFunction
    method.beta
    (method.iterate k)
    (method.multiplier k)
    (method.pointDirection k)
    (method.multiplierDirection k)
    (method.quarteringCount k)

/-- Stage acceptance is the quartered-step acceptance predicate on the recorded directions and count. -/
theorem acceptedStepAt_iff
    (method : LagrangeNewtonMethod Point Multiplier) (k : ℕ) :
    method.acceptedStepAt k ↔
      IsLagrangeNewtonAcceptedStep
        method.meritFunction
        method.beta
        (method.iterate k)
        (method.multiplier k)
        (method.pointDirection k)
        (method.multiplierDirection k)
        (method.quarteringCount k) := Iff.rfl

/-- At a continuing stage `k ≥ 1`, the recorded Newton directions solve the direction equation. -/
theorem directionsSolveEquation_at
    (method : LagrangeNewtonMethod Point Multiplier) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.solvesDirectionEquationAt k :=
  method.directionsSolveEquation k hk hcont

/-- At a continuing stage `k ≥ 1`, the recorded quartering count is the first accepted count. -/
theorem acceptedStepAt_of_not_terminated
    (method : LagrangeNewtonMethod Point Multiplier) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.acceptedStepAt k := by
  rcases method.stop_or_step k hk with hstop | hstep
  · exact False.elim (hcont hstop)
  · exact hstep.1

/-- At a continuing stage `k ≥ 1`, the recorded step size satisfies the sufficient decrease test. -/
theorem sufficientDecrease_at
    (method : LagrangeNewtonMethod Point Multiplier) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    lagrangeNewtonSufficientDecrease
      method.meritFunction
      method.beta
      (method.iterate k)
      (method.multiplier k)
      (method.pointDirection k)
      (method.multiplierDirection k)
      (method.stepSizeAt k) :=
  (method.acceptedStepAt_of_not_terminated hk hcont).1

/-- At a continuing stage `k ≥ 1`, every trial with a smaller quartering count fails the sufficient
decrease test. -/
theorem minimal_quarteringCount
    (method : LagrangeNewtonMethod Point Multiplier) {k j : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) (hj : j < method.quarteringCount k) :
    ¬ lagrangeNewtonSufficientDecrease
      method.meritFunction
      method.beta
      (method.iterate k)
      (method.multiplier k)
      (method.pointDirection k)
      (method.multiplierDirection k)
      (lagrangeNewtonStepSize j) :=
  (method.acceptedStepAt_of_not_terminated hk hcont).2 j hj

/-- At a continuing stage `k ≥ 1`, the accepted quartered step updates both the primal point and
the multiplier. -/
theorem stepUpdate_at
    (method : LagrangeNewtonMethod Point Multiplier) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    lagrangeNewtonStepUpdate
      method.iterate
      method.multiplier
      method.pointDirection
      method.multiplierDirection
      method.quarteringCount
      k := by
  rcases method.stop_or_step k hk with hstop | hstep
  · exact False.elim (hcont hstop)
  · exact hstep.2

/-- At a continuing stage `k ≥ 1`, the next primal point is `x_k + α • δx_k` at the accepted size. -/
theorem iterate_succ_eq_trialPoint
    (method : LagrangeNewtonMethod Point Multiplier) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.iterate (k + 1) =
      lagrangeNewtonTrialPoint
        (method.iterate k)
        (method.pointDirection k)
        (method.stepSizeAt k) :=
  (method.stepUpdate_at hk hcont).1

/-- At a continuing stage `k ≥ 1`, the next multiplier is `λ_k + α • δλ_k` at the accepted size. -/
theorem multiplier_succ_eq_trialMultiplier
    (method : LagrangeNewtonMethod Point Multiplier) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.multiplier (k + 1) =
      lagrangeNewtonTrialMultiplier
        (method.multiplier k)
        (method.multiplierDirection k)
        (method.stepSizeAt k) :=
  (method.stepUpdate_at hk hcont).2

end LagrangeNewtonMethod

end
