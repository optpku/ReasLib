module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.PositivePenaltyParameters
public import ReasLib.Optimization.Algorithms.SPIDER

import ReasLib.Probability.Independence.MeasurePreserving

/-!
# Stochastic linearized augmented Lagrangian trajectories

`TrajectoryData` records the oracle samples and the primal-dual iterates for a
fixed-penalty run. Each step minimizes the model with a clipped SPIDER gradient
estimate. The record includes measurability and independence of the pre-batch
state from the fresh samples.

The module defines the mean squares of the gradient error and the primal step.
It also relates almost-sure prefix admissibility to a pathwise admissible
version and transports trajectories along measure-preserving maps.
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace LALM.StochasticRun

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- A stochastic fixed-penalty NR-LALM run driven by independent SPIDER samples and
the projected recursive gradient estimate. -/
structure TrajectoryData
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    {Param : Type*} {coeff : PositivePenaltyParameters Param}
    (params : Param) (Q B b : ℕ+) where
  /-- The jointly indexed family of oracle samples. -/
  sample : ℕ → ℕ → Ω → Ξ
  /-- The generated random primal points. -/
  point : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  /-- The generated random multipliers. -/
  multiplier : ℕ → Ω → EuclideanSpace ℝ (Fin m)
  /-- The generated random primal steps. -/
  step : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  /-- Every sample coordinate has the oracle sample law. -/
  hasLaw_sample : ∀ k i, ProbabilityTheory.HasLaw (sample k i) ν P
  /-- All sample coordinates are mutually independent. -/
  independent_sample :
    ProbabilityTheory.iIndepFun (fun ki : ℕ × ℕ ↦ sample ki.1 ki.2) P
  /-- The state fixed before iteration `k` is independent of the fresh batch
  sampled at that iteration. -/
  independent_preBatchState_sample (k : ℕ) :
    ProbabilityTheory.IndepFun
      (fun ω ↦
        (point k ω, point (k - 1) ω, multiplier k ω,
          if k = 0 then 0 else
            SPIDER.rawEstimate oracle point sample Q B b (k - 1) ω))
      (fun ω i ↦ sample k i ω) P
  /-- Every recursively generated raw estimate is almost everywhere measurable. -/
  aemeasurable_rawEstimate (k : ℕ) :
    AEMeasurable (SPIDER.rawEstimate oracle point sample Q B b k) P
  /-- Every generated primal point is almost everywhere measurable. -/
  aemeasurable_point (k : ℕ) : AEMeasurable (point k) P
  /-- Every generated multiplier is almost everywhere measurable. -/
  aemeasurable_multiplier (k : ℕ) : AEMeasurable (multiplier k) P
  /-- Every generated primal step is almost everywhere measurable. -/
  aemeasurable_step (k : ℕ) : AEMeasurable (step k) P
  /-- The point sequence starts at the specified initial point on every sample path. -/
  point_zero (ω : Ω) : point 0 ω = x₀
  /-- The multiplier sequence starts at the specified initial multiplier on every sample path. -/
  multiplier_zero (ω : Ω) : multiplier 0 ω = multiplier₀
  /-- Each step minimizes the LALM model driven by the projected SPIDER estimate. -/
  minimizes_step (k : ℕ) (ω : Ω) :
    IsMinOn (stepModelWithGradient c
      (SPIDER.estimate h.gradientBound oracle point sample Q B b k ω)
      (@PositivePenaltyParameters.penalty _ coeff params)
      (@PositivePenaltyParameters.proximal _ coeff params)
      (point k ω) (multiplier k ω)) Set.univ (step k ω)
  /-- Each sample path updates its primal point by the stored step. -/
  point_succ (k : ℕ) (ω : Ω) : point (k + 1) ω = point k ω + step k ω
  /-- Each sample path uses the classical multiplier update at the new point. -/
  multiplier_succ (k : ℕ) (ω : Ω) :
    multiplier (k + 1) ω = multiplier k ω +
      @PositivePenaltyParameters.penalty _ coeff params • c (point (k + 1) ω)

/-- A stochastic fixed-penalty NR-LALM run with the selected positive penalty
and proximal coefficients. -/
abbrev Trajectory
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    {Param : Type*} [coeff : PositivePenaltyParameters Param]
    (params : Param) (Q B b : ℕ+) :=
  TrajectoryData (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b

namespace Trajectory

export TrajectoryData (mk)

variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {Param : Type*}

section

variable [coeff : PositivePenaltyParameters Param]
variable {params : Param} {Q B b : ℕ+}

/-- Construct a stochastic run from explicit samples, iterate sequences, and
certificates for all sampling and update laws. -/
def ofSequences
    (sample : ℕ → ℕ → Ω → Ξ)
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (multiplier : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (step : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hasLaw_sample : ∀ k i, ProbabilityTheory.HasLaw (sample k i) ν P)
    (independent_sample :
      ProbabilityTheory.iIndepFun (fun ki : ℕ × ℕ ↦ sample ki.1 ki.2) P)
    (independent_preBatchState_sample : ∀ k,
      ProbabilityTheory.IndepFun
        (fun ω ↦
          (point k ω, point (k - 1) ω, multiplier k ω,
            if k = 0 then 0 else
              SPIDER.rawEstimate oracle point sample Q B b (k - 1) ω))
        (fun ω i ↦ sample k i ω) P)
    (aemeasurable_rawEstimate : ∀ k,
      AEMeasurable (SPIDER.rawEstimate oracle point sample Q B b k) P)
    (aemeasurable_point : ∀ k, AEMeasurable (point k) P)
    (aemeasurable_multiplier : ∀ k, AEMeasurable (multiplier k) P)
    (aemeasurable_step : ∀ k, AEMeasurable (step k) P)
    (point_zero : ∀ ω, point 0 ω = x₀)
    (multiplier_zero : ∀ ω, multiplier 0 ω = multiplier₀)
    (minimizes_step : ∀ k ω,
      IsMinOn (stepModelWithGradient c
        (SPIDER.estimate h.gradientBound oracle point sample Q B b k ω)
        (PositivePenaltyParameters.penalty params)
        (PositivePenaltyParameters.proximal params)
        (point k ω) (multiplier k ω)) Set.univ (step k ω))
    (point_succ : ∀ k ω, point (k + 1) ω = point k ω + step k ω)
    (multiplier_succ : ∀ k ω,
      multiplier (k + 1) ω = multiplier k ω +
        PositivePenaltyParameters.penalty params • c (point (k + 1) ω)) :
    TrajectoryData (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b :=
  { sample
    point
    multiplier
    step
    hasLaw_sample
    independent_sample
    independent_preBatchState_sample
    aemeasurable_rawEstimate
    aemeasurable_point
    aemeasurable_multiplier
    aemeasurable_step
    point_zero
    multiplier_zero
    minimizes_step
    point_succ
    multiplier_succ }

end

variable {coeff : PositivePenaltyParameters Param}
variable {params : Param} {Q B b : ℕ+}

/-- The jointly indexed family of oracle samples. -/
abbrev sample
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) :=
  TrajectoryData.sample run

/-- The generated random primal points. -/
abbrev point
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) :=
  TrajectoryData.point run

/-- The generated random multipliers. -/
abbrev multiplier
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) :=
  TrajectoryData.multiplier run

/-- The generated random primal steps. -/
abbrev step
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) :=
  TrajectoryData.step run

/-- Every sample coordinate has the oracle sample law. -/
theorem hasLaw_sample
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k i : ℕ) : ProbabilityTheory.HasLaw (run.sample k i) ν P :=
  TrajectoryData.hasLaw_sample run k i

/-- All sample coordinates are mutually independent. -/
theorem independent_sample
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) :
    ProbabilityTheory.iIndepFun (fun ki : ℕ × ℕ ↦ run.sample ki.1 ki.2) P :=
  TrajectoryData.independent_sample run

/-- The state fixed before iteration `k` is independent of the fresh batch
sampled at that iteration. -/
theorem independent_preBatchState_sample
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    ProbabilityTheory.IndepFun
      (fun ω ↦
        (run.point k ω, run.point (k - 1) ω, run.multiplier k ω,
          if k = 0 then 0 else
            SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω))
      (fun ω i ↦ run.sample k i ω) P :=
  TrajectoryData.independent_preBatchState_sample run k

/-- Every recursively generated raw estimate is almost everywhere measurable. -/
theorem aemeasurable_rawEstimate
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    AEMeasurable (SPIDER.rawEstimate oracle run.point run.sample Q B b k) P :=
  TrajectoryData.aemeasurable_rawEstimate run k

/-- Every generated primal point is almost everywhere measurable. -/
theorem aemeasurable_point
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    AEMeasurable (run.point k) P :=
  TrajectoryData.aemeasurable_point run k

/-- Every generated multiplier is almost everywhere measurable. -/
theorem aemeasurable_multiplier
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    AEMeasurable (run.multiplier k) P :=
  TrajectoryData.aemeasurable_multiplier run k

/-- Every generated primal step is almost everywhere measurable. -/
theorem aemeasurable_step
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    AEMeasurable (run.step k) P :=
  TrajectoryData.aemeasurable_step run k

/-- The point sequence starts at the specified initial point on every sample path. -/
theorem point_zero
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (ω : Ω) :
    run.point 0 ω = x₀ :=
  TrajectoryData.point_zero run ω

/-- The multiplier sequence starts at the specified initial multiplier on every sample path. -/
theorem multiplier_zero
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (ω : Ω) :
    run.multiplier 0 ω = multiplier₀ :=
  TrajectoryData.multiplier_zero run ω

/-- Each step minimizes the LALM model driven by the projected SPIDER estimate. -/
theorem minimizes_step
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) (ω : Ω) :
    IsMinOn (stepModelWithGradient c
      (SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω)
      (@PositivePenaltyParameters.penalty _ coeff params)
      (@PositivePenaltyParameters.proximal _ coeff params)
      (run.point k ω) (run.multiplier k ω)) Set.univ (run.step k ω) :=
  TrajectoryData.minimizes_step run k ω

/-- Each sample path updates its primal point by the stored step. -/
theorem point_succ
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) (ω : Ω) :
    run.point (k + 1) ω = run.point k ω + run.step k ω :=
  TrajectoryData.point_succ run k ω

/-- Each sample path uses the classical multiplier update at the new point. -/
theorem multiplier_succ
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) (ω : Ω) :
    run.multiplier (k + 1) ω = run.multiplier k ω +
      @PositivePenaltyParameters.penalty _ coeff params • c (run.point (k + 1) ω) :=
  TrajectoryData.multiplier_succ run k ω

/-- A stochastic run exposes its sampling/estimator conditions and its
LALM initialization and update laws. -/
theorem spec (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) :
    ((∀ k i, ProbabilityTheory.HasLaw (run.sample k i) ν P) ∧
      ProbabilityTheory.iIndepFun (fun ki : ℕ × ℕ ↦ run.sample ki.1 ki.2) P ∧
      (∀ k, ProbabilityTheory.IndepFun
        (fun ω ↦
          (run.point k ω, run.point (k - 1) ω, run.multiplier k ω,
            if k = 0 then 0 else
              SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω))
        (fun ω i ↦ run.sample k i ω) P) ∧
      ∀ k, AEMeasurable
        (SPIDER.rawEstimate oracle run.point run.sample Q B b k) P ∧
        AEMeasurable (run.point k) P ∧ AEMeasurable (run.multiplier k) P ∧
        AEMeasurable (run.step k) P) ∧
    ((∀ ω, run.point 0 ω = x₀ ∧ run.multiplier 0 ω = multiplier₀) ∧
      ∀ k ω,
        IsMinOn (stepModelWithGradient c
          (SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω)
          (@PositivePenaltyParameters.penalty _ coeff params)
          (@PositivePenaltyParameters.proximal _ coeff params)
          (run.point k ω) (run.multiplier k ω))
            Set.univ (run.step k ω) ∧
        run.point (k + 1) ω = run.point k ω + run.step k ω ∧
        run.multiplier (k + 1) ω =
          run.multiplier k ω + @PositivePenaltyParameters.penalty _ coeff params •
            c (run.point (k + 1) ω)) := by
  exact ⟨⟨run.hasLaw_sample, run.independent_sample,
    run.independent_preBatchState_sample,
    fun k ↦ ⟨run.aemeasurable_rawEstimate k, run.aemeasurable_point k,
      run.aemeasurable_multiplier k, run.aemeasurable_step k⟩⟩,
    ⟨fun ω ↦ ⟨run.point_zero ω, run.multiplier_zero ω⟩,
      fun k ω ↦ ⟨run.minimizes_step k ω, run.point_succ k ω,
        run.multiplier_succ k ω⟩⟩⟩

/-- The projected gradient estimator associated with a stochastic run. -/
@[expose] noncomputable def gradientEstimate
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω

/-- The run-facing estimator is the clipped recursive SPIDER estimate. -/
theorem gradientEstimate_apply
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    run.gradientEstimate k ω =
      SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω := rfl

/-- The projected gradient error associated with a stochastic run. -/
@[expose] noncomputable def gradientError
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  SPIDER.error h.gradientBound oracle run.point run.sample Q B b k ω

/-- The run-facing gradient error is the estimator minus the deterministic gradient. -/
theorem gradientError_apply
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    run.gradientError k ω =
      run.gradientEstimate k ω - gradient f (run.point k ω) := rfl

/-- The expected squared norm of the projected gradient error at one iteration. -/
@[expose] noncomputable def gradientErrorMeanSquare
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) : ℝ :=
  MeasureTheory.integral P (fun ω => ‖run.gradientError k ω‖ ^ 2)

/-- The gradient-error mean square is its defining Bochner integral. -/
theorem gradientErrorMeanSquare_def
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    run.gradientErrorMeanSquare k = MeasureTheory.integral P (fun ω => ‖run.gradientError k ω‖ ^ 2) := rfl

/-- The expected squared norm of the primal step at one iteration. -/
@[expose] noncomputable def stepMeanSquare
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) : ℝ :=
  MeasureTheory.integral P (fun ω => ‖run.step k ω‖ ^ 2)

/-- The step mean square is its defining Bochner integral. -/
theorem stepMeanSquare_def
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    run.stepMeanSquare k = MeasureTheory.integral P (fun ω => ‖run.step k ω‖ ^ 2) := rfl

/-- Every step mean square is nonnegative. -/
theorem stepMeanSquare_nonneg
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    0 ≤ run.stepMeanSquare k := by
  -- Unfold the expectation and use pointwise nonnegativity of squared norms.
  rw [run.stepMeanSquare_def]
  exact integral_nonneg fun ω ↦ sq_nonneg ‖run.step k ω‖

/-- Every batch through a horizon is independent of the state fixed before
that batch is sampled. -/
def HasFreshBatches
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) : Prop :=
  ∀ k < K, ProbabilityTheory.IndepFun
    (fun ω ↦
      (run.point k ω, run.point (k - 1) ω, run.multiplier k ω,
        if k = 0 then 0 else
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω))
    (fun ω i ↦ run.sample k i ω) P

/-- Freshness through a horizon means pre-batch-state independence at every
iteration below that horizon. -/
theorem hasFreshBatches_iff
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) :
    run.HasFreshBatches K ↔
      ∀ k < K, ProbabilityTheory.IndepFun
        (fun ω ↦
          (run.point k ω, run.point (k - 1) ω, run.multiplier k ω,
            if k = 0 then 0 else
              SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω))
        (fun ω i ↦ run.sample k i ω) P := by
  -- Unfolding the named freshness predicate exposes exactly the stated condition.
  rfl

/-- The fresh-batch condition stored by a stochastic run holds through every
finite horizon. -/
theorem hasFreshBatches
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) : run.HasFreshBatches K := by
  intro k hk
  exact run.independent_preBatchState_sample k

/-- Every primal point used through a stochastic prefix lies in the regularity
region on every sample path. -/
def PointsInRegion
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) : Prop :=
  ∀ k < K, ∀ ω, run.point k ω ∈ h.region

/-- Pointwise region membership through a stochastic prefix is exactly the
corresponding pathwise condition at every index below the horizon. -/
theorem pointsInRegion_iff
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) :
    run.PointsInRegion K ↔ ∀ k < K, ∀ ω, run.point k ω ∈ h.region := Iff.rfl

/-- A stochastic prefix is admissible when every sample-path segment lies in the
regularity region through all completed iterations. -/
def IsAdmissiblePrefix
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) : Prop :=
  ∀ k < K, ∀ ω, segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region

/-- A stochastic prefix is almost surely admissible when all of its completed
segments lie in the regularity region on almost every sample path. -/
def IsAEAdmissiblePrefix
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) : Prop :=
  ∀ᵐ ω ∂P, ∀ k < K,
    segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region

/-- The squared primal steps are integrable through the
specified finite prefix. -/
abbrev HasIntegrableStepSquares
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) : Prop :=
  ∀ k < K, Integrable (fun ω ↦ ‖run.step k ω‖ ^ 2) P

/-- Stochastic prefix admissibility is pathwise segment containment at every
index below the horizon. -/
theorem isAdmissiblePrefix_iff
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) :
    run.IsAdmissiblePrefix K ↔
      ∀ k < K, ∀ ω, segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region := Iff.rfl

/-- Almost-sure prefix admissibility is simultaneous segment containment up to
the specified horizon on almost every sample path. -/
theorem isAEAdmissiblePrefix_iff
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) :
    run.IsAEAdmissiblePrefix K ↔
      ∀ᵐ ω ∂P, ∀ k < K,
        segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region := Iff.rfl

/-- Pathwise admissibility implies almost-sure admissibility. -/
theorem IsAdmissiblePrefix.isAE
    {run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b} {K : ℕ}
    (h_admissible : run.IsAdmissiblePrefix K) :
    run.IsAEAdmissiblePrefix K := by
  filter_upwards [] with ω
  intro k hk
  exact h_admissible k hk ω

omit [MeasurableSpace Ω] in
/-- The raw SPIDER estimate commutes with a common
reindexing of all sample-space-dependent inputs. -/
private lemma rawEstimate_comp_right {Ω' : Type*}
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (sample : ℕ → ℕ → Ω → Ξ) (redirect : Ω' → Ω) (k : ℕ) (ω : Ω') :
    SPIDER.rawEstimate oracle
        (fun j ω' ↦ point j (redirect ω'))
        (fun j i ω' ↦ sample j i (redirect ω')) Q B b k ω =
      SPIDER.rawEstimate oracle point sample Q B b k (redirect ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [SPIDER.rawEstimate]
      split
      · rfl
      · simp only [ih]

/-- An almost-surely admissible stochastic run has an almost-everywhere equal
version whose prefix is admissible on every sample path. -/
theorem IsAEAdmissiblePrefix.exists_pathwiseVersion
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) (h_admissible : run.IsAEAdmissiblePrefix K) :
    ∃ run' : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b,
      run'.IsAdmissiblePrefix K ∧
      (∀ k, run'.point k =ᵐ[P] run.point k) ∧
      (∀ k, run'.multiplier k =ᵐ[P] run.multiplier k) ∧
      (∀ k, run'.step k =ᵐ[P] run.step k) ∧
      (∀ k, run'.gradientError k =ᵐ[P] run.gradientError k) := by
  classical
  let Good : Ω → Prop := fun ω ↦ ∀ k < K,
    segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region
  have hGoodAE : ∀ᵐ ω ∂P, Good ω := h_admissible
  obtain ⟨ω₀, hω₀⟩ := hGoodAE.exists
  let redirect : Ω → Ω := fun ω ↦ if Good ω then ω else ω₀
  have hredirectGood (ω : Ω) : Good (redirect ω) := by
    by_cases hω : Good ω
    · simp only [redirect, hω, if_true]
    · simpa only [redirect, hω, if_false] using hω₀
  have hredirectEq : ∀ᵐ ω ∂P, redirect ω = ω := by
    filter_upwards [hGoodAE] with ω hω
    simp only [redirect, hω, if_true]
  let sample' : ℕ → ℕ → Ω → Ξ :=
    fun k i ω ↦ run.sample k i (redirect ω)
  let point' : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k ω ↦ run.point k (redirect ω)
  let multiplier' : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun k ω ↦ run.multiplier k (redirect ω)
  let step' : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k ω ↦ run.step k (redirect ω)
  have hsampleAE (k i : ℕ) : sample' k i =ᵐ[P] run.sample k i := by
    filter_upwards [hredirectEq] with ω hω
    simp only [sample', hω]
  have hpointAE (k : ℕ) : point' k =ᵐ[P] run.point k := by
    filter_upwards [hredirectEq] with ω hω
    simp only [point', hω]
  have hmultiplierAE (k : ℕ) : multiplier' k =ᵐ[P] run.multiplier k := by
    filter_upwards [hredirectEq] with ω hω
    simp only [multiplier', hω]
  have hstepAE (k : ℕ) : step' k =ᵐ[P] run.step k := by
    filter_upwards [hredirectEq] with ω hω
    simp only [step', hω]
  have hraw (k : ℕ) (ω : Ω) :
      SPIDER.rawEstimate oracle point' sample' Q B b k ω =
        SPIDER.rawEstimate oracle run.point run.sample Q B b k (redirect ω) := by
    exact rawEstimate_comp_right run.point run.sample redirect k ω
  have hrawAE (k : ℕ) :
      SPIDER.rawEstimate oracle point' sample' Q B b k =ᵐ[P]
        SPIDER.rawEstimate oracle run.point run.sample Q B b k := by
    filter_upwards [hredirectEq] with ω hω
    rw [hraw, hω]
  have hstateAE (k : ℕ) :
      (fun ω ↦
        (run.point k ω, run.point (k - 1) ω, run.multiplier k ω,
          if k = 0 then 0 else
            SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω))
        =ᵐ[P]
      (fun ω ↦
        (point' k ω, point' (k - 1) ω, multiplier' k ω,
          if k = 0 then 0 else
            SPIDER.rawEstimate oracle point' sample' Q B b (k - 1) ω)) := by
    filter_upwards [hredirectEq] with ω hω
    simp only [point', multiplier', hω]
    split
    · rfl
    · rw [hraw, hω]
  have hbatchAE (k : ℕ) :
      (fun ω i ↦ run.sample k i ω) =ᵐ[P]
        (fun ω i ↦ sample' k i ω) := by
    filter_upwards [hredirectEq] with ω hω
    funext i
    simp only [sample', hω]
  have hminimizes (k : ℕ) (ω : Ω) :
      IsMinOn (stepModelWithGradient c
        (SPIDER.estimate h.gradientBound oracle point' sample' Q B b k ω)
        (@PositivePenaltyParameters.penalty _ coeff params)
        (@PositivePenaltyParameters.proximal _ coeff params)
        (point' k ω) (multiplier' k ω))
          Set.univ (step' k ω) := by
    simpa only [point', multiplier', step', SPIDER.estimate_apply, hraw] using
      run.minimizes_step k (redirect ω)
  let run' : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b :=
    { sample := sample'
      point := point'
      multiplier := multiplier'
      step := step'
      hasLaw_sample := fun k i ↦
        (run.hasLaw_sample k i).congr (hsampleAE k i)
      independent_sample := (ProbabilityTheory.iIndepFun_congr
        (fun ki : ℕ × ℕ ↦ (hsampleAE ki.1 ki.2).symm)).mp run.independent_sample
      independent_preBatchState_sample := fun k ↦
        (run.independent_preBatchState_sample k).congr (hstateAE k) (hbatchAE k)
      aemeasurable_rawEstimate := fun k ↦
        (run.aemeasurable_rawEstimate k).congr (hrawAE k).symm
      aemeasurable_point := fun k ↦
        (run.aemeasurable_point k).congr (hpointAE k).symm
      aemeasurable_multiplier := fun k ↦
        (run.aemeasurable_multiplier k).congr (hmultiplierAE k).symm
      aemeasurable_step := fun k ↦
        (run.aemeasurable_step k).congr (hstepAE k).symm
      point_zero := fun ω ↦ run.point_zero (redirect ω)
      multiplier_zero := fun ω ↦ run.multiplier_zero (redirect ω)
      minimizes_step := hminimizes
      point_succ := fun k ω ↦ run.point_succ k (redirect ω)
      multiplier_succ := fun k ω ↦ run.multiplier_succ k (redirect ω) }
  have hgradientErrorAE (k : ℕ) :
      run'.gradientError k =ᵐ[P] run.gradientError k := by
    filter_upwards [hredirectEq] with ω hω
    rw [run'.gradientError_apply, run.gradientError_apply,
      run'.gradientEstimate_apply, run.gradientEstimate_apply]
    change SPIDER.clip h.gradientBound
        (SPIDER.rawEstimate oracle point' sample' Q B b k ω) -
          gradient f (point' k ω) =
      SPIDER.clip h.gradientBound
        (SPIDER.rawEstimate oracle run.point run.sample Q B b k ω) -
          gradient f (run.point k ω)
    rw [hraw, hω]
    simp only [point', hω]
  refine ⟨run', ?_, ?_, ?_, ?_, hgradientErrorAE⟩
  · intro k hk ω
    exact hredirectGood ω k hk
  · intro k
    exact hpointAE k
  · intro k
    exact hmultiplierAE k
  · intro k
    exact hstepAE k

/-- Segment admissibility implies the pointwise region condition needed by the
SPIDER estimator. -/
theorem IsAdmissiblePrefix.pointsInRegion
    {run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b} {K : ℕ}
    (h_admissible : run.IsAdmissiblePrefix K) : run.PointsInRegion K := by
  intro k hk ω
  exact h_admissible k hk ω (left_mem_segment ℝ _ _)

section

universe w

variable {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Pull back all oracle samples of a stochastic run
along a map of probability spaces. -/
@[expose] def pullSample
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (k j : ℕ) (ω : Ω') : Ξ :=
  run.sample k j (φ ω)

/-- Pull back all primal iterates of a stochastic run
along a map of probability spaces. -/
@[expose] def pullPoint
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (k : ℕ) (ω : Ω') : EuclideanSpace ℝ (Fin n) :=
  run.point k (φ ω)

/-- Pull back all multiplier iterates of a stochastic
run along a map of probability spaces. -/
@[expose] def pullMultiplier
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (k : ℕ) (ω : Ω') : EuclideanSpace ℝ (Fin m) :=
  run.multiplier k (φ ω)

/-- Pull back all primal steps of a stochastic run
along a map of probability spaces. -/
@[expose] def pullStep
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (k : ℕ) (ω : Ω') : EuclideanSpace ℝ (Fin n) :=
  run.step k (φ ω)

omit [MeasurableSpace Ω'] in
/-- The recursive raw estimate formed from pulled
sequences is the pullback of the original raw estimate. -/
private lemma rawEstimate_pullback
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (k : ℕ) (ω : Ω') :
    SPIDER.rawEstimate oracle (pullPoint run φ) (pullSample run φ)
        Q B b k ω =
      SPIDER.rawEstimate oracle run.point run.sample Q B b k (φ ω) := by
  exact rawEstimate_comp_right run.point run.sample φ k ω

omit [MeasurableSpace Ω'] in
/-- The projected estimator formed from pulled
sequences is the pullback of the original projected estimator. -/
private lemma estimate_pullback
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (k : ℕ) (ω : Ω') :
    SPIDER.estimate h.gradientBound oracle (pullPoint run φ) (pullSample run φ)
        Q B b k ω =
      SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k (φ ω) := by
  rw [SPIDER.estimate_apply, SPIDER.estimate_apply,
    rawEstimate_pullback run φ k ω]

omit [IsProbabilityMeasure P'] in
/-- Pulled oracle samples retain the oracle law. -/
private lemma pullSample_hasLaw
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k j : ℕ) :
    ProbabilityTheory.HasLaw (pullSample run φ k j) ν P' := by
  unfold pullSample
  simpa only [Function.comp_def] using
    (run.hasLaw_sample k j).comp hφ.hasLaw

/-- Pulled oracle samples remain mutually
independent. -/
private lemma pullSample_iIndepFun
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    ProbabilityTheory.iIndepFun
      (fun ki : ℕ × ℕ ↦ pullSample run φ ki.1 ki.2) P' := by
  have hMeasurable : AEMeasurable
      (fun (ω : Ω) (ki : ℕ × ℕ) ↦ run.sample ki.1 ki.2 ω) P := by
    apply aemeasurable_pi_lambda
    intro ki
    exact (run.hasLaw_sample ki.1 ki.2).aemeasurable
  exact run.independent_sample.comp_measurePreserving hφ hMeasurable

/-- The pulled pre-batch state remains independent
of its pulled fresh sample batch. -/
private lemma pullPreBatchState_indep_sample
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : ℕ) :
    ProbabilityTheory.IndepFun
      (fun ω ↦
        (pullPoint run φ k ω, pullPoint run φ (k - 1) ω,
          pullMultiplier run φ k ω,
          if k = 0 then 0 else
            SPIDER.rawEstimate oracle (pullPoint run φ) (pullSample run φ)
              Q B b (k - 1) ω))
      (fun ω j ↦ pullSample run φ k j ω) P' := by
  let U : Ω →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    fun ω ↦
      (run.point k ω, run.point (k - 1) ω, run.multiplier k ω,
        if k = 0 then 0 else
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω)
  let V : Ω → (ℕ → Ξ) := fun ω j ↦ run.sample k j ω
  have hU : AEMeasurable U P := by
    have hpointCurrent := run.aemeasurable_point k
    have hpointPrevious := run.aemeasurable_point (k - 1)
    have hmultiplier := run.aemeasurable_multiplier k
    have hraw : AEMeasurable
        (fun ω ↦ if k = 0 then 0 else
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω) P := by
      by_cases hk : k = 0
      · simp only [hk, if_true]
        exact aemeasurable_const
      · simp only [hk, if_false]
        exact run.aemeasurable_rawEstimate (k - 1)
    exact hpointCurrent.prodMk
      (hpointPrevious.prodMk (hmultiplier.prodMk hraw))
  have hV : AEMeasurable V P := by
    apply aemeasurable_pi_lambda
    intro j
    exact (run.hasLaw_sample k j).aemeasurable
  have hIndep : ProbabilityTheory.IndepFun U V P := by
    exact run.independent_preBatchState_sample k
  have hPull := hIndep.comp_measurePreserving hφ hU hV
  simpa only [U, V, pullPoint, pullMultiplier, pullSample,
    rawEstimate_pullback] using hPull

omit [IsProbabilityMeasure P'] in
/-- Pulled raw estimates are almost everywhere
measurable. -/
private lemma pullRawEstimate_aemeasurable
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : ℕ) :
    AEMeasurable
      (SPIDER.rawEstimate oracle (pullPoint run φ) (pullSample run φ) Q B b k)
      P' := by
  have hcomp := (run.aemeasurable_rawEstimate k).comp_quasiMeasurePreserving
    hφ.quasiMeasurePreserving
  have heq : SPIDER.rawEstimate oracle (pullPoint run φ) (pullSample run φ)
      Q B b k = fun ω ↦
        SPIDER.rawEstimate oracle run.point run.sample Q B b k (φ ω) := by
    funext ω
    exact rawEstimate_pullback run φ k ω
  rwa [heq]

omit [IsProbabilityMeasure P'] in
/-- Pulled primal iterates are almost everywhere
measurable. -/
private lemma pullPoint_aemeasurable
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : ℕ) :
    AEMeasurable (pullPoint run φ k) P' := by
  exact (run.aemeasurable_point k).comp_quasiMeasurePreserving
    hφ.quasiMeasurePreserving

omit [IsProbabilityMeasure P'] in
/-- Pulled multiplier iterates are almost everywhere
measurable. -/
private lemma pullMultiplier_aemeasurable
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : ℕ) :
    AEMeasurable (pullMultiplier run φ k) P' := by
  exact (run.aemeasurable_multiplier k).comp_quasiMeasurePreserving
    hφ.quasiMeasurePreserving

omit [IsProbabilityMeasure P'] in
/-- Pulled primal steps are almost everywhere
measurable. -/
private lemma pullStep_aemeasurable
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : ℕ) :
    AEMeasurable (pullStep run φ k) P' := by
  exact (run.aemeasurable_step k).comp_quasiMeasurePreserving
    hφ.quasiMeasurePreserving

omit [MeasurableSpace Ω'] in
/-- A pulled run starts at the same prescribed
primal point. -/
private lemma pullPoint_zero
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (ω : Ω') :
    pullPoint run φ 0 ω = x₀ := by
  exact run.point_zero (φ ω)

omit [MeasurableSpace Ω'] in
/-- A pulled run starts at the same prescribed
multiplier. -/
private lemma pullMultiplier_zero
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (ω : Ω') :
    pullMultiplier run φ 0 ω = multiplier₀ := by
  exact run.multiplier_zero (φ ω)

omit [MeasurableSpace Ω'] in
/-- Every pulled step minimizes the same pathwise
quadratic model as its source step. -/
private lemma pullStep_minimizes
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (k : ℕ) (ω : Ω') :
    IsMinOn (stepModelWithGradient c
      (SPIDER.estimate h.gradientBound oracle (pullPoint run φ)
        (pullSample run φ) Q B b k ω)
      ((@PositivePenaltyParameters.penalty _ coeff params))
      ((@PositivePenaltyParameters.proximal _ coeff params))
      (pullPoint run φ k ω) (pullMultiplier run φ k ω))
      Set.univ (pullStep run φ k ω) := by
  simpa only [pullPoint, pullMultiplier, pullStep,
    estimate_pullback] using run.minimizes_step k (φ ω)

omit [MeasurableSpace Ω'] in
/-- Pulled primal iterates obey the original
pathwise point update. -/
private lemma pullPoint_succ
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (k : ℕ) (ω : Ω') :
    pullPoint run φ (k + 1) ω =
      pullPoint run φ k ω + pullStep run φ k ω := by
  exact run.point_succ k (φ ω)

omit [MeasurableSpace Ω'] in
/-- Pulled multiplier iterates obey the original
pathwise multiplier update. -/
private lemma pullMultiplier_succ
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (k : ℕ) (ω : Ω') :
    pullMultiplier run φ (k + 1) ω = pullMultiplier run φ k ω +
      (@PositivePenaltyParameters.penalty _ coeff params) • c (pullPoint run φ (k + 1) ω) := by
  exact run.multiplier_succ k (φ ω)

/-- A stochastic run can be transported to any
probability space mapping measure-preservingly to its original space. -/
noncomputable def pullback
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    Trajectory (coeff := coeff) h oracle P' x₀ multiplier₀ params Q B b :=
  { sample := pullSample run φ
    point := pullPoint run φ
    multiplier := pullMultiplier run φ
    step := pullStep run φ
    hasLaw_sample := pullSample_hasLaw run φ hφ
    independent_sample := pullSample_iIndepFun run φ hφ
    independent_preBatchState_sample := pullPreBatchState_indep_sample run φ hφ
    aemeasurable_rawEstimate := pullRawEstimate_aemeasurable run φ hφ
    aemeasurable_point := pullPoint_aemeasurable run φ hφ
    aemeasurable_multiplier := pullMultiplier_aemeasurable run φ hφ
    aemeasurable_step := pullStep_aemeasurable run φ hφ
    point_zero := pullPoint_zero run φ
    multiplier_zero := pullMultiplier_zero run φ
    minimizes_step := pullStep_minimizes run φ
    point_succ := pullPoint_succ run φ
    multiplier_succ := pullMultiplier_succ run φ }

/-- The sample projection of a pulled stochastic run
is the pulled sample sequence. -/
@[simp] theorem pullback_sample
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    (pullback run φ hφ).sample = pullSample run φ := by
  rfl

/-- The point projection of a pulled stochastic run
is the pulled point sequence. -/
@[simp] theorem pullback_point
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    (pullback run φ hφ).point = pullPoint run φ := by
  rfl

/-- The multiplier projection of a pulled stochastic
run is the pulled multiplier sequence. -/
@[simp] theorem pullback_multiplier
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    (pullback run φ hφ).multiplier = pullMultiplier run φ := by
  rfl

/-- The step projection of a pulled stochastic run
is the pulled step sequence. -/
@[simp] theorem pullback_step
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    (pullback run φ hφ).step = pullStep run φ := by
  rfl

/-- The complete observable trajectory of a
stochastic run records its samples, points, multipliers, and steps. -/
abbrev Observable (Ξ : Type u) (n m : ℕ) :=
  (ℕ → ℕ → Ξ) ×
    (ℕ → EuclideanSpace ℝ (Fin n)) ×
    (ℕ → EuclideanSpace ℝ (Fin m)) ×
    (ℕ → EuclideanSpace ℝ (Fin n))

/-- Package every random component of one stochastic
run into its complete trajectory observable. -/
@[expose] def observable
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (ω : Ω) : Observable Ξ n m :=
  (fun k j ↦ run.sample k j ω,
    fun k ↦ run.point k ω,
    fun k ↦ run.multiplier k ω,
    fun k ↦ run.step k ω)

/-- The complete trajectory observable of a
stochastic run is almost everywhere measurable. -/
lemma aemeasurable_observable
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) :
    AEMeasurable run.observable P := by
  have hsample : AEMeasurable
      (fun ω k j ↦ run.sample k j ω) P := by
    apply aemeasurable_pi_lambda
    intro k
    apply aemeasurable_pi_lambda
    intro j
    exact (run.hasLaw_sample k j).aemeasurable
  have hpoint : AEMeasurable (fun ω k ↦ run.point k ω) P := by
    apply aemeasurable_pi_lambda
    exact run.aemeasurable_point
  have hmultiplier : AEMeasurable (fun ω k ↦ run.multiplier k ω) P := by
    apply aemeasurable_pi_lambda
    exact run.aemeasurable_multiplier
  have hstep : AEMeasurable (fun ω k ↦ run.step k ω) P := by
    apply aemeasurable_pi_lambda
    exact run.aemeasurable_step
  exact hsample.prodMk (hpoint.prodMk (hmultiplier.prodMk hstep))

/-- The full observable of a pulled-back trajectory is obtained by precomposing
the original observable with the measure-preserving map. -/
@[simp] theorem observable_pullback
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (ω : Ω') :
    (run.pullback φ hφ).observable ω = run.observable (φ ω) := by
  rfl

end

end Trajectory

end LALM.StochasticRun

end
