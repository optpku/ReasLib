/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Run
import Mathlib.Tactic.Positivity

/-!
# Comparison constants for the base method

The primal comparison coefficient augments the proximal and penalty terms
with the Lipschitz bounds for the objective gradient and constraint
Jacobian. The multiplier comparison coefficient scales the squared
primal coefficients by the inverse square of the linear independence
constraint qualification (LICQ) modulus.

The stochastic KKT residual coefficient is the maximum of the coefficients
for squared primal steps and squared gradient errors, including the
multiplier contribution to feasibility. This maximum is nonnegative.
-/

public section

namespace LALM

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

namespace Uncorrected

/-- The primal-step constant determined by the proximal and penalty parameters. -/
@[expose] noncomputable def primalConstant (h : EqualityConstrained.Regularity f c)
    (delta beta rho : ℝ) : ℝ :=
  beta + rho * h.constraintGradientBound * LALM.linearizationConstant h * delta

/-- The comparison constant augments the primal-step constant by the objective and
constraint regularity terms. -/
@[expose] noncomputable def primalComparisonConstant (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) : ℝ :=
  primalConstant h delta beta rho + h.gradientLipschitz +
    h.constraintGradientLipschitz * multiplierBound

/-- The multiplier-primal comparison constant determined by the LICQ modulus. -/
@[expose] noncomputable def multiplierPrimalConstant (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) : ℝ :=
  (4 / h.licqModulus ^ 2) *
    max ((primalConstant h delta beta rho) ^ 2)
      ((primalComparisonConstant h delta beta rho multiplierBound) ^ 2)

end Uncorrected

/-- The stochastic KKT-residual constant determined by the primal, multiplier,
and gradient-error comparison coefficients. -/
@[expose]
noncomputable def stochasticResidualConstant (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) : ℝ :=
  max
    (2 * Uncorrected.primalComparisonConstant h delta beta rho multiplierBound ^ 2 +
      Uncorrected.multiplierPrimalConstant h delta beta rho multiplierBound / rho ^ 2)
    (2 + LALM.multiplierErrorConstant h / rho ^ 2)

/-- The stochastic residual constant has its defining maximum formula. -/
theorem stochasticResidualConstant_def (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) :
    stochasticResidualConstant h delta beta rho multiplierBound =
      max
        (2 * Uncorrected.primalComparisonConstant h delta beta rho multiplierBound ^ 2 +
          Uncorrected.multiplierPrimalConstant h delta beta rho multiplierBound / rho ^ 2)
        (2 + LALM.multiplierErrorConstant h / rho ^ 2) := rfl

/-- The stochastic KKT-residual comparison constant is nonnegative for any
real step radius, proximal parameter, penalty and multiplier bound. -/
theorem stochasticResidualConstant_nonneg (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) :
    0 ≤ stochasticResidualConstant h delta beta rho multiplierBound := by
  rw [stochasticResidualConstant_def]
  have hsecond : 0 ≤ 2 + multiplierErrorConstant h / rho ^ 2 := by
    rw [multiplierErrorConstant_def]
    positivity
  exact hsecond.trans (le_max_right _ _)

end LALM

end
