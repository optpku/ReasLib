/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Defs

/-!
# Lyapunov potentials and scalar bounds for LALM

A step-corrected potential adds a weighted squared preceding step to a
scalar sequence. The Lyapunov lower-bound value subtracts a
penalty-scaled multiplier term from the objective lower bound.

The stochastic constants give the weight of gradient errors in Lyapunov
descent, the initial budget for squared steps from a radius and potential
gap, and the weight that transfers accumulated error into that budget.
-/

public section

namespace LALM

/-- The scalar Lyapunov lower-bound value obtained by subtracting the multiplier
correction from the objective lower bound. -/
@[expose] noncomputable def lyapunovLowerBoundValue
    (objectiveLower multiplierBound rho : ℝ) : ℝ :=
  objectiveLower - multiplierBound ^ 2 / (2 * rho)

/-- The multiplier correction in the scalar Lyapunov lower bound is the squared
multiplier bound divided by twice the penalty. -/
theorem lyapunovLowerBoundValue_def (objectiveLower multiplierBound rho : ℝ) :
    lyapunovLowerBoundValue objectiveLower multiplierBound rho =
      objectiveLower - multiplierBound ^ 2 / (2 * rho) := rfl

/-- Add a weighted squared norm of the preceding step to each value of a real
sequence. At index zero, natural-number subtraction selects step zero. -/
@[expose] noncomputable def stepCorrectedPotential {E : Type*} [SeminormedAddCommGroup E]
    (base : ℕ → ℝ) (step : ℕ → E) (weight : ℝ) (k : ℕ) : ℝ :=
  base k + weight * ‖step (k - 1)‖ ^ 2

/-- At index `k`, the corrected potential is the base value plus the correction
weight times the squared norm of the step at index `k - 1`. -/
theorem stepCorrectedPotential_apply {E : Type*} [SeminormedAddCommGroup E]
    (base : ℕ → ℝ) (step : ℕ → E) (weight : ℝ) (k : ℕ) :
    stepCorrectedPotential base step weight k = base k + weight * ‖step (k - 1)‖ ^ 2 := rfl

/-- The coefficient weighting two consecutive stochastic gradient errors in
Lyapunov descent, given the proximal coefficient, penalty, and multiplier-error constant. -/
@[expose] noncomputable def stochasticLyapunovErrorConstant
    (beta rho multiplierError : ℝ) : ℝ :=
  2 / beta + multiplierError / rho

/-- The stochastic Lyapunov error coefficient is twice the inverse proximal
coefficient plus the multiplier-error constant divided by the penalty. -/
theorem stochasticLyapunovErrorConstant_def (beta rho multiplierError : ℝ) :
    stochasticLyapunovErrorConstant beta rho multiplierError =
      2 / beta + multiplierError / rho := rfl

/-- The initial allowance for accumulated squared stochastic primal steps,
given a step radius and upper and lower potential values. -/
@[expose] noncomputable def initialStepBudget
    (delta beta initialPotential lowerPotential : ℝ) : ℝ :=
  delta ^ 2 + 4 * (initialPotential - lowerPotential) / beta

/-- The initial step budget is the squared radius plus four times the potential
gap divided by the proximal coefficient. -/
theorem initialStepBudget_def (delta beta initialPotential lowerPotential : ℝ) :
    initialStepBudget delta beta initialPotential lowerPotential =
      delta ^ 2 + 4 * (initialPotential - lowerPotential) / beta := rfl

/-- The weight transferring accumulated gradient error to the bound on
accumulated squared primal steps. -/
@[expose] noncomputable def gradientErrorStepWeight (beta lyapunovError : ℝ) : ℝ :=
  8 * lyapunovError / beta

/-- The gradient-error step weight is eight times the Lyapunov error coefficient
divided by the proximal coefficient. -/
theorem gradientErrorStepWeight_def (beta lyapunovError : ℝ) :
    gradientErrorStepWeight beta lyapunovError = 8 * lyapunovError / beta := rfl

end LALM

end
