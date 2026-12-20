/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticRun
public import ReasLib.Probability.Process.Survival

/-!
# Localization sets for LALM

The deterministic objective threshold adds a penalty-scaled multiplier allowance
to the initial-potential bound. The stochastic threshold adds an estimator-error
allowance inversely proportional to confidence. The joint sublevel imposes this
objective threshold and bounds the constraint norm by twice the multiplier bound
divided by the penalty.

The region conditions require a closed thickening of the sublevel or of a set
containing it to lie inside the regularity region. Stochastic survival through a
horizon means that every positive-index iterate through that horizon lies in the
localization set.
-/

public section

namespace LALM.Localization

/-- The deterministic initial-potential bound adds a gradient-radius term and
two penalty-scaled corrections to the initial objective value. -/
@[expose] noncomputable def initialPotentialBound (initialObjective : ℝ)
    (gradientBound : NNReal) (delta rho multiplierBound : NNRealˣ)
    (multiplierPrimalCoefficient : ℝ) : ℝ :=
  initialObjective + gradientBound * delta +
    4 * multiplierBound ^ 2 / rho + (multiplierPrimalCoefficient / rho) * delta ^ 2

/-- The initial-potential bound adds the gradient bound times the step radius,
four times the squared multiplier bound divided by the penalty, and the
multiplier-primal coefficient times the squared step radius divided by the penalty. -/
theorem initialPotentialBound_def (initialObjective : ℝ) (gradientBound : NNReal)
    (delta rho multiplierBound : NNRealˣ) (multiplierPrimalCoefficient : ℝ) :
    initialPotentialBound initialObjective gradientBound delta rho multiplierBound
        multiplierPrimalCoefficient =
      initialObjective + gradientBound * delta +
        4 * multiplierBound ^ 2 / rho + (multiplierPrimalCoefficient / rho) * delta ^ 2 := rfl

/-- The deterministic objective threshold adds the squared multiplier bound
divided by twice the penalty to the initial-potential bound. -/
@[expose] noncomputable def objectiveBound (potentialBound : ℝ)
    (rho multiplierBound : NNRealˣ) : ℝ :=
  potentialBound + multiplierBound ^ 2 / (2 * rho)

/-- The difference between the deterministic objective threshold and the
initial-potential bound is given by the multiplier correction. -/
theorem objectiveBound_def (potentialBound : ℝ) (rho multiplierBound : NNRealˣ) :
    objectiveBound potentialBound rho multiplierBound =
      potentialBound + multiplierBound ^ 2 / (2 * rho) := rfl

/-- The stochastic objective threshold adds twice the product of the Lyapunov
error coefficient and the average error coefficient, divided by the confidence
parameter, to the deterministic threshold. -/
@[expose] noncomputable def stochasticObjectiveBound
    (deterministicBound lyapunovError averageError confidence : ℝ) : ℝ :=
  deterministicBound + 2 * lyapunovError * averageError / confidence

/-- The confidence correction to the deterministic objective threshold is
`2 * lyapunovError * averageError / confidence`. -/
theorem stochasticObjectiveBound_def
    (deterministicBound lyapunovError averageError confidence : ℝ) :
    stochasticObjectiveBound deterministicBound lyapunovError averageError confidence =
      deterministicBound + 2 * lyapunovError * averageError / confidence := rfl

/-- The joint objective–feasibility sublevel consists of points whose objective
value is at most the threshold and whose residual norm is at most twice the
multiplier bound divided by the penalty. -/
@[expose] def sublevel {X Y : Type*} [Norm Y] (f : X → ℝ) (c : X → Y)
    (threshold : ℝ) (rho multiplierBound : NNRealˣ) : Set X :=
  {x | f x ≤ threshold ∧ ‖c x‖ ≤ 2 * multiplierBound / rho}

/-- Membership in the joint sublevel is equivalent to satisfying both the
objective threshold and the residual norm bound. -/
theorem mem_sublevel {X Y : Type*} [Norm Y] (f : X → ℝ) (c : X → Y)
    (threshold : ℝ) (rho multiplierBound : NNRealˣ) (x : X) :
    x ∈ sublevel f c threshold rho multiplierBound ↔
      f x ≤ threshold ∧ ‖c x‖ ≤ 2 * multiplierBound / rho := Iff.rfl

/-- The region condition requires the closed step-radius thickening of the
joint objective–feasibility sublevel to lie inside the given region. -/
@[expose] def RegionCondition {X Y : Type*} [PseudoEMetricSpace X] [Norm Y]
    (f : X → ℝ) (c : X → Y) (threshold : ℝ) (delta rho multiplierBound : NNRealˣ)
    (region : Set X) : Prop :=
  Metric.cthickening (delta : ℝ) (sublevel f c threshold rho multiplierBound) ⊆ region

/-- The region condition is equivalent to containment of the closed
step-radius thickening of the joint sublevel in the region. -/
theorem regionCondition_iff {X Y : Type*} [PseudoEMetricSpace X] [Norm Y]
    (f : X → ℝ) (c : X → Y) (threshold : ℝ) (delta rho multiplierBound : NNRealˣ)
    (region : Set X) :
    RegionCondition f c threshold delta rho multiplierBound region ↔
      Metric.cthickening (delta : ℝ) (sublevel f c threshold rho multiplierBound) ⊆ region :=
  Iff.rfl

/-- A buffered region `X` contains the inner set, and its closed
`δ`-thickening lies in the ambient region. -/
@[expose] def BufferedRegion {E : Type*} [PseudoEMetricSpace E]
    (inner X region : Set E) (δ : ℝ) : Prop :=
  inner ⊆ X ∧ Metric.cthickening δ X ⊆ region

/-- The buffered region condition is equivalent to inclusion of the inner set
in `X` and inclusion of the closed `δ`-thickening of `X` in the ambient region. -/
theorem bufferedRegion_iff {E : Type*} [PseudoEMetricSpace E]
    (inner X region : Set E) (δ : ℝ) :
    BufferedRegion inner X region δ ↔ inner ⊆ X ∧ Metric.cthickening δ X ⊆ region :=
  Iff.rfl

/-- The inner-set inclusion and closed-thickening inclusion together establish
the buffered region condition. -/
theorem BufferedRegion.of {E : Type*} [PseudoEMetricSpace E]
    {inner X region : Set E} {δ : ℝ}
    (h_inner : inner ⊆ X) (h_thickening : Metric.cthickening δ X ⊆ region) :
    BufferedRegion inner X region δ :=
  ⟨h_inner, h_thickening⟩

/-- A buffered region contains its inner set. -/
theorem BufferedRegion.inner_subset {E : Type*} [PseudoEMetricSpace E]
    {inner X region : Set E} {δ : ℝ} (h : BufferedRegion inner X region δ) :
    inner ⊆ X := h.1

/-- The closed thickening of a buffered region lies in the ambient region. -/
theorem BufferedRegion.thickening_subset {E : Type*} [PseudoEMetricSpace E]
    {inner X region : Set E} {δ : ℝ} (h : BufferedRegion inner X region δ) :
    Metric.cthickening δ X ⊆ region := h.2

end LALM.Localization

namespace LALM.StochasticRun.Localization

open MeasureTheory

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {Param : Type*} [coeff : PositivePenaltyParameters Param]
variable {params : Param} {Q B b : ℕ+}

variable {coeff}

/-- The event that the stochastic run does not leave `X` by iteration `K`. -/
@[expose] def survivalEvent
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) : Set Ω :=
  ProbabilityTheory.survivalEvent
    (run.point) X 1 K

/-- Survival through `K` is equivalent to membership in `X` at every index `1, …, K`. -/
theorem mem_survivalEvent
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (ω : Ω) :
    ω ∈ survivalEvent run X K ↔
      ∀ j ∈ Set.Icc 1 K, run.point j ω ∈ X :=
  ProbabilityTheory.mem_survivalEvent
    (run.point) X 1 K ω

end LALM.StochasticRun.Localization

end
