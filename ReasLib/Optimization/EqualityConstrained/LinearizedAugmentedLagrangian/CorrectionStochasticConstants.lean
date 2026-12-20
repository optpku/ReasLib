/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionLocalization
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Lyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticComplexity
public import ReasLib.Optimization.StochasticOracle
import Mathlib.Tactic.Positivity

/-!
# Constants for the stochastic analysis of corrected LALM

The initial step budget combines the squared step radius with a scaled
Lyapunov potential gap. The positive error-to-step coefficient converts
squared gradient error into an allowance for squared base steps. Together
with the oracle noise level, these quantities define the constants for the
average gradient error and base-step energy bounds.

The residual comparison constant controls the contributions of base steps
and gradient errors to the squared KKT residual. Combining it with the
two average bound constants gives the stochastic complexity constant.
-/

public section

open MeasureTheory
open scoped NNReal

namespace LALM.Correction

universe u

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- The corrected stochastic Lyapunov error coefficient. -/
@[expose] noncomputable def lyapunovErrorConstant (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  LALM.stochasticLyapunovErrorConstant params.beta params.rho (LALM.multiplierErrorConstant h)

/-- The corrected Lyapunov error coefficient adds twice the inverse proximal coefficient
to the multiplier-error constant divided by the penalty. -/
theorem lyapunovErrorConstant_def (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    lyapunovErrorConstant h params =
      2 / params.beta + LALM.multiplierErrorConstant h / params.rho := by
  -- Expose the two terms in the corrected Lyapunov error coefficient.
  rfl

/-- The corrected initial stochastic step allowance. -/
@[expose] noncomputable def initialStepBound (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  LALM.initialStepBudget params.delta params.beta
    (initialPotentialBound h params) (lyapunovLowerBound h params)

/-- The corrected initial step allowance adds the squared radius to four times the
potential gap divided by the proximal coefficient. -/
theorem initialStepBound_def (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    initialStepBound h params = params.delta ^ 2 +
      4 * (initialPotentialBound h params - lyapunovLowerBound h params) /
        params.beta := by
  -- Expose the initial step allowance from its proof-free definition.
  rfl

/-- The corrected coefficient transferring stochastic gradient error to step size. -/
@[expose] noncomputable def errorStepConstant (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  LALM.gradientErrorStepWeight params.beta (lyapunovErrorConstant h params)

/-- The corrected error-step coefficient `D₁` is eight times the Lyapunov error
coefficient divided by the proximal coefficient. -/
theorem errorStepConstant_def (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    errorStepConstant h params = 8 * lyapunovErrorConstant h params / params.beta := by
  -- Expose the corrected error-to-step coefficient.
  rfl

/-- The corrected stochastic error-step coefficient is strictly positive. -/
theorem errorStepConstant_pos
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) :
    0 < errorStepConstant h params := by
  -- The positive proximal contribution dominates the nonnegative multiplier term.
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hfirst : 0 < (2 : ℝ) / params.beta := by positivity
  have hsecond :
      0 ≤ LALM.multiplierErrorConstant h / params.rho := by
    rw [LALM.multiplierErrorConstant_def]
    positivity
  have hlyapunov : 0 < lyapunovErrorConstant h params := by
    rw [lyapunovErrorConstant_def]
    exact add_pos_of_pos_of_nonneg hfirst hsecond
  rw [errorStepConstant_def]
  positivity

/-- The corrected average stochastic-gradient error constant. -/
@[expose] noncomputable def errorAverageConstant (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
    (initialStepBound h params) (errorStepConstant h params)

/-- The corrected average error constant adds twice the squared oracle noise level to
the ratio of the initial step allowance to the error-step coefficient. -/
theorem errorAverageConstant_def (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    errorAverageConstant h oracle params = 2 * oracle.noiseLevel ^ 2 +
      initialStepBound h params / errorStepConstant h params := by
  -- Expose the corrected average gradient-error allowance.
  rfl

/-- The corrected average base-step constant. -/
@[expose] noncomputable def stepAverageConstant (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  LALM.StochasticComplexity.stepAverageConstant oracle.noiseLevel
    (initialStepBound h params) (errorStepConstant h params)

/-- The corrected average base-step constant is twice the sum of the initial step
allowance and the squared oracle noise level weighted by the error-step coefficient. -/
theorem stepAverageConstant_def (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    stepAverageConstant h oracle params =
      2 * errorStepConstant h params * oracle.noiseLevel ^ 2 +
        2 * initialStepBound h params := by
  -- Expose the corrected average base-step allowance.
  rfl

/-- The corrected stochastic KKT-residual comparison constant. -/
@[expose] noncomputable def stochasticResidualConstant
    (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) : ℝ :=
  max
    (2 * primalComparisonConstant h delta beta rho multiplierBound ^ 2 +
      multiplierPrimalConstant h delta beta rho multiplierBound / rho ^ 2)
    (2 + LALM.multiplierErrorConstant h / rho ^ 2)

/-- The corrected stochastic residual constant has its explicit maximum formula. -/
theorem stochasticResidualConstant_def
    (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) :
    stochasticResidualConstant h delta beta rho multiplierBound =
      max
        (2 * primalComparisonConstant h delta beta rho multiplierBound ^ 2 +
          multiplierPrimalConstant h delta beta rho multiplierBound / rho ^ 2)
        (2 + LALM.multiplierErrorConstant h / rho ^ 2) := by
  -- Expose the two residual-comparison branches in the defining maximum.
  rfl

/-- The corrected direct stochastic residual-complexity constant. -/
@[expose] noncomputable def stochasticComplexityConstant
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  LALM.StochasticComplexity.complexityConstant
    (stochasticResidualConstant h params.delta params.beta params.rho params.multiplierBound)
    oracle.noiseLevel (initialStepBound h params) (errorStepConstant h params)

/-- The corrected stochastic complexity constant is twice the residual coefficient
times the sum of the average base-step and gradient-error constants. -/
theorem stochasticComplexityConstant_def
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    stochasticComplexityConstant h oracle params =
      2 * stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (stepAverageConstant h oracle params + errorAverageConstant h oracle params) := by
  -- Expose the corrected residual and moment factors in the complexity constant.
  rfl

end LALM.Correction

end
