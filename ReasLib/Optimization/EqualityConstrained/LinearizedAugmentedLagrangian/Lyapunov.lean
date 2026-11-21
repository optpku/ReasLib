module

public import Mathlib.Analysis.Normed.Group.Defs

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

end LALM

end
