/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionDescent
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticPrefixBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Lyapunov

/-!
# One-step energy for stochastic correction runs

The stochastic Lyapunov value is the augmented Lagrangian plus the squared norm of
the preceding base step, weighted by the multiplier-primal constant divided by the
penalty. An admissible correction step with bounded base step and multipliers gives
pointwise fixed-multiplier descent by half the proximal coefficient times the
squared base-step norm. An admissible prefix supplies these bounds at every interior
transition.
-/

public section

open MeasureTheory
open scoped LALM NNReal

namespace LALM.Correction.StochasticRun

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+}

/-- The corrected stochastic Lyapunov value is the augmented Lagrangian at the current
point and multiplier plus the squared norm of the preceding base step, weighted by the
multiplier-primal constant divided by the penalty. At index zero the step index is zero. -/
@[expose] noncomputable def lyapunov
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) : ℝ :=
  LALM.stepCorrectedPotential
    (fun j ↦ ℒ[f, c; params.rho](run.point j ω, run.multiplier j ω))
    (fun j ↦ run.baseStep j ω)
    (multiplierPrimalConstant h params.delta params.beta params.rho
      params.multiplierBound / params.rho) k

/-- At each iteration and sample, the corrected stochastic Lyapunov value splits into
its current augmented-Lagrangian value and weighted preceding base-step square. -/
theorem lyapunov_def
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    run.lyapunov k ω =
      ℒ[f, c; params.rho](run.point k ω, run.multiplier k ω) +
        (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
            ‖run.baseStep (k - 1) ω‖ ^ 2 := by
  exact LALM.stepCorrectedPotential_apply _ _ _ _

/-- On a sample path with an admissible corrected step, a bounded base step, and
bounded multipliers through the current iteration, the fixed-multiplier augmented
Lagrangian decreases by the proximal coefficient over two times the squared base-step
norm, up to the squared gradient error weighted by two over the proximal coefficient. -/
theorem augmentedLagrangianDescent_of_bounds
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (omega : Ω)
    (hadm : IsAdmissible h (run.point k omega) (run.baseStep k omega))
    (hstep : ‖run.baseStep k omega‖ ≤ params.delta)
    (hMultiplier : ∀ j ≤ k,
      ‖run.multiplier j omega‖ ≤ params.multiplierBound) :
    ℒ[f, c; params.rho](run.point (k + 1) omega, run.multiplier k omega) ≤
      ℒ[f, c; params.rho](run.point k omega, run.multiplier k omega) -
        (params.beta / 2) * ‖run.baseStep k omega‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k omega‖ ^ 2 := by
  have hminimizes :
      IsMinOn (LALM.stepModelWithGradient c (run.gradientEstimate k omega)
        params.rho params.beta (run.point k omega) (run.multiplier k omega))
          Set.univ (run.baseStep k omega) := by
    simpa only [run.gradientEstimate_apply] using run.minimizes_baseStep k omega
  have hdescent := augmentedLagrangianDescent_of_transitionBounds h params
    (run.point k omega) (run.multiplier k omega) (run.gradientEstimate k omega)
    (run.baseStep k omega) hminimizes hadm hstep
    (run.normEffectiveMultiplier_le k omega hMultiplier)
  simpa only [run.point_succ, run.gradientError_apply] using hdescent

/-- An admissible prefix gives the fixed-multiplier augmented-Lagrangian descent
bound at each iteration strictly inside the prefix and every sample. -/
theorem augmentedLagrangianDescent
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N) (hk : k < N)
    (omega : Ω) :
    ℒ[f, c; params.rho](run.point (k + 1) omega, run.multiplier k omega) ≤
      ℒ[f, c; params.rho](run.point k omega, run.multiplier k omega) -
        (params.beta / 2) * ‖run.baseStep k omega‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k omega‖ ^ 2 := by
  -- Project the active transition and the multiplier prefix at this sample path.
  have hnormBounds := run.admissiblePrefix_normBounds N h_admissible
  exact run.augmentedLagrangianDescent_of_bounds k omega
    ((run.isAdmissiblePrefix_iff N).1 h_admissible k hk omega)
    (hnormBounds.1 k hk omega)
    (fun j hj ↦ hnormBounds.2 j (hj.trans (Nat.le_of_lt hk)) omega)

end LALM.Correction.StochasticRun

end
