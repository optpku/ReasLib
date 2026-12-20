/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.SPIDER.Schedule
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticRun

/-!
# SPIDER scheduling for stochastic linearized augmented Lagrangian runs

`LALM.StochasticRun.ScheduledTrajectory` specializes a trajectory to the
SPIDER refresh period and refresh batch size for a horizon `K`. The rounded
update batch size depends on the refresh period, the weight of the gradient
error in the step bound, and the oracle's mean-square Lipschitz constant.
-/

public section

open MeasureTheory

namespace LALM.StochasticRun

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- A stochastic NR-LALM trajectory with the given positive penalty and proximal
coefficients and the SPIDER schedule for horizon `K`. The inner batch size uses
the supplied error-step weight and the oracle's mean-square Lipschitz constant. -/
abbrev ScheduledTrajectory
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    {Param : Type*} (coeff : PositivePenaltyParameters Param)
    (params : Param) (errorStepWeight : ℝ) (K : ℕ) :=
  Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params
    (SPIDER.refreshPeriod K) (SPIDER.refreshBatchSize K)
    (SPIDER.roundedInnerBatchSize errorStepWeight oracle.meanSquareLipschitz (SPIDER.refreshPeriod K))

end LALM.StochasticRun

end
