/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import ReasLib.Optimization.Algorithms.SPIDER
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionParameters

/-!
# Stochastic corrected LALM runs

A corrected stochastic run uses a clipped SPIDER estimate in the base
model and evaluates the multiplier update at the corrected primal point.
It records the oracle sample laws and independence of each fresh batch
from the state used to form the estimate. The module defines the
gradient-error and base-step mean squares.

An almost surely admissible finite prefix has a pathwise admissible
version at the same horizon. Its iterates, base steps, and gradient errors
agree almost everywhere with those of the original run.
-/

public section

open MeasureTheory
open scoped NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- A stochastic NR-LALM+SOC run driven by independent SPIDER samples. -/
structure StochasticRun
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (params : Parameters h x₀ multiplier₀) (Q B b : ℕ+) where
  /-- The jointly indexed oracle samples. -/
  sample : ℕ → ℕ → Ω → Ξ
  /-- The corrected random primal points. -/
  point : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  /-- The random classical multipliers. -/
  multiplier : ℕ → Ω → EuclideanSpace ℝ (Fin m)
  /-- The random base-model steps. -/
  baseStep : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  /-- Each sample coordinate has the oracle law. -/
  hasLaw_sample : ∀ k i, ProbabilityTheory.HasLaw (sample k i) ν P
  /-- All sample coordinates are mutually independent. -/
  independent_sample :
    ProbabilityTheory.iIndepFun (fun ki : ℕ × ℕ ↦ sample ki.1 ki.2) P
  /-- The state fixed before iteration `k` is independent of its fresh sample batch. -/
  independent_preBatchState_sample (k : ℕ) :
    ProbabilityTheory.IndepFun
      (fun ω ↦
        (point k ω, point (k - 1) ω, multiplier k ω,
          if k = 0 then 0 else
            SPIDER.rawEstimate oracle point sample Q B b (k - 1) ω))
      (fun ω i ↦ sample k i ω) P
  /-- Each recursive raw estimate is almost everywhere measurable. -/
  aemeasurable_rawEstimate (k : ℕ) :
    AEMeasurable (SPIDER.rawEstimate oracle point sample Q B b k) P
  /-- Each corrected point is almost everywhere measurable. -/
  aemeasurable_point (k : ℕ) : AEMeasurable (point k) P
  /-- Each multiplier is almost everywhere measurable. -/
  aemeasurable_multiplier (k : ℕ) : AEMeasurable (multiplier k) P
  /-- Each base step is almost everywhere measurable. -/
  aemeasurable_baseStep (k : ℕ) : AEMeasurable (baseStep k) P
  /-- The point sequence has the prescribed initialization. -/
  point_zero (ω : Ω) : point 0 ω = x₀
  /-- The multiplier sequence has the prescribed initialization. -/
  multiplier_zero (ω : Ω) : multiplier 0 ω = multiplier₀
  /-- Every base step minimizes the stochastic-gradient model. -/
  minimizes_baseStep (k : ℕ) (ω : Ω) :
    IsMinOn (LALM.stepModelWithGradient c
      (SPIDER.estimate h.gradientBound oracle point sample Q B b k ω)
      params.rho params.beta (point k ω) (multiplier k ω)) Set.univ (baseStep k ω)
  /-- Every sample path applies the corrected primal update. -/
  point_succ (k : ℕ) (ω : Ω) :
    point (k + 1) ω = nextPoint c (point k ω) (baseStep k ω)
  /-- Every sample path applies the classical multiplier update at the corrected point. -/
  multiplier_succ (k : ℕ) (ω : Ω) :
    multiplier (k + 1) ω =
      nextMultiplier c params.rho (point k ω) (multiplier k ω) (baseStep k ω)

namespace StochasticRun

variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀} {Q B b : ℕ+}

/-- Construct a corrected stochastic run from explicit samples, sequences, and laws. -/
@[expose] def ofSequences
    (sample : ℕ → ℕ → Ω → Ξ)
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (multiplier : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (baseStep : ℕ → Ω → EuclideanSpace ℝ (Fin n))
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
    (aemeasurable_baseStep : ∀ k, AEMeasurable (baseStep k) P)
    (point_zero : ∀ ω, point 0 ω = x₀)
    (multiplier_zero : ∀ ω, multiplier 0 ω = multiplier₀)
    (minimizes_baseStep : ∀ k ω,
      IsMinOn (LALM.stepModelWithGradient c
        (SPIDER.estimate h.gradientBound oracle point sample Q B b k ω)
        params.rho params.beta (point k ω) (multiplier k ω)) Set.univ (baseStep k ω))
    (point_succ : ∀ k ω,
      point (k + 1) ω = nextPoint c (point k ω) (baseStep k ω))
    (multiplier_succ : ∀ k ω,
      multiplier (k + 1) ω =
        nextMultiplier c params.rho (point k ω) (multiplier k ω) (baseStep k ω)) :
    StochasticRun h oracle P x₀ multiplier₀ params Q B b :=
  { sample
    point
    multiplier
    baseStep
    hasLaw_sample
    independent_sample
    independent_preBatchState_sample
    aemeasurable_rawEstimate
    aemeasurable_point
    aemeasurable_multiplier
    aemeasurable_baseStep
    point_zero
    multiplier_zero
    minimizes_baseStep
    point_succ
    multiplier_succ }

/-- A corrected stochastic run exposes its sampling and corrected-update semantics. -/
theorem spec (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) :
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
        AEMeasurable (run.baseStep k) P) ∧
    ((∀ ω, run.point 0 ω = x₀ ∧ run.multiplier 0 ω = multiplier₀) ∧
      ∀ k ω,
        IsMinOn (LALM.stepModelWithGradient c
          (SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω)
          params.rho params.beta (run.point k ω) (run.multiplier k ω))
            Set.univ (run.baseStep k ω) ∧
        run.point (k + 1) ω =
          nextPoint c (run.point k ω) (run.baseStep k ω) ∧
        run.multiplier (k + 1) ω = nextMultiplier c params.rho
          (run.point k ω) (run.multiplier k ω) (run.baseStep k ω)) := by
  -- Collect the owner projections into the two public semantic blocks.
  exact ⟨⟨run.hasLaw_sample, run.independent_sample,
    run.independent_preBatchState_sample,
    fun k ↦ ⟨run.aemeasurable_rawEstimate k, run.aemeasurable_point k,
      run.aemeasurable_multiplier k, run.aemeasurable_baseStep k⟩⟩,
    ⟨fun ω ↦ ⟨run.point_zero ω, run.multiplier_zero ω⟩,
      fun k ω ↦ ⟨run.minimizes_baseStep k ω, run.point_succ k ω,
        run.multiplier_succ k ω⟩⟩⟩

/-- The explicit correction used by a corrected stochastic run. -/
@[expose] noncomputable def correction
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  step c (run.point k ω) (run.baseStep k ω)

/-- A stochastic run-facing correction is the correction of its base step. -/
theorem correction_apply
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    run.correction k ω = step c (run.point k ω) (run.baseStep k ω) := by
  -- Unfold the run-facing correction at the requested sample path.
  rfl

/-- A corrected stochastic prefix is almost surely admissible when both segments
of every corrected transition lie in the regularity region. -/
@[expose] def IsAEAdmissiblePrefix
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) : Prop :=
  ∀ᵐ ω ∂P, ∀ k < K,
    IsAdmissible h (run.point k ω) (run.baseStep k ω)

/-- Almost-sure corrected admissibility is simultaneous containment of the
base-to-trial and trial-to-corrected segments. -/
theorem isAEAdmissiblePrefix_iff
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) :
    run.IsAEAdmissiblePrefix K ↔ ∀ᵐ ω ∂P, ∀ k < K,
      segment ℝ (run.point k ω) (trialPoint (run.point k ω) (run.baseStep k ω)) ⊆
          h.region ∧
        segment ℝ (trialPoint (run.point k ω) (run.baseStep k ω))
          (nextPoint c (run.point k ω) (run.baseStep k ω)) ⊆ h.region := by
  -- Rewrite each pathwise admissibility assertion to its two segment conditions.
  simp only [IsAEAdmissiblePrefix, isAdmissible_iff]

namespace UniformOutput

/-- The corrected primal point selected at the successor of the uniform index. -/
@[expose] def point (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) :
    ℕ × Ω → EuclideanSpace ℝ (Fin n) :=
  fun output ↦ run.point (output.1 + 1) output.2

/-- The corrected multiplier selected at the successor of the uniform index. -/
@[expose] def multiplier (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) :
    ℕ × Ω → EuclideanSpace ℝ (Fin m) :=
  fun output ↦ run.multiplier (output.1 + 1) output.2

/-- The corrected uniform-output point has its defining evaluation formula. -/
theorem point_apply (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (output : ℕ × Ω) :
    point run output = run.point (output.1 + 1) output.2 := by
  -- Evaluate the selected-point map at the given index and sample.
  rfl

/-- The corrected uniform-output multiplier has its defining evaluation formula. -/
theorem multiplier_apply
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (output : ℕ × Ω) :
    multiplier run output = run.multiplier (output.1 + 1) output.2 := by
  -- Evaluate the selected-multiplier map at the given index and sample.
  rfl

end UniformOutput

end StochasticRun

end LALM.Correction

open scoped ENNReal

namespace LALM.Correction.StochasticRun

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀} {Q B b : ℕ+}

/-- The gradient estimate of a corrected stochastic run is the recursive SPIDER
estimate clipped at the regularity gradient bound. -/
@[expose] noncomputable def gradientEstimate
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω

/-- At each iteration and sample path, the corrected gradient estimate is the
clipped SPIDER estimate evaluated on the run’s points and samples. -/
theorem gradientEstimate_apply
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    run.gradientEstimate k ω =
      SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω := by
  -- Expose the proof-free estimator definition.
  rfl

/-- The corrected stochastic gradient error is the clipped SPIDER estimate minus
the objective gradient at the current corrected point. -/
@[expose] noncomputable def gradientError
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  run.gradientEstimate k ω - gradient f (run.point k ω)

/-- The gradient error at each iteration and sample path is the pointwise
difference between the run estimate and the objective gradient. -/
theorem gradientError_apply
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    run.gradientError k ω =
      run.gradientEstimate k ω - gradient f (run.point k ω) := by
  -- Expose the proof-free gradient-error definition.
  rfl

/-- On each sample path, subtracting the gradient error from the corrected run’s
gradient estimate recovers the objective gradient at the current point. -/
theorem gradient_eq_gradientEstimate_sub_gradientError
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    gradient f (run.point k ω) =
      run.gradientEstimate k ω - run.gradientError k ω := by
  rw [run.gradientError_apply, sub_sub_cancel]

/-- The gradient-error mean square at an iteration is the real Bochner integral
of the squared error norm under the run law. -/
@[expose] noncomputable def gradientErrorMeanSquare
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) : ℝ :=
  ∫ ω, ‖run.gradientError k ω‖ ^ 2 ∂P

/-- The gradient-error mean square is the integral of the squared gradient-error
norm with respect to the run law. -/
theorem gradientErrorMeanSquare_def
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) :
    run.gradientErrorMeanSquare k =
      ∫ ω, ‖run.gradientError k ω‖ ^ 2 ∂P := by
  -- Expose the proof-free moment definition.
  rfl

/-- The base-step mean square at an iteration is the real Bochner integral of
the squared norm of the stored base step under the run law. -/
@[expose] noncomputable def baseStepMeanSquare
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) : ℝ :=
  ∫ ω, ‖run.baseStep k ω‖ ^ 2 ∂P

/-- The base-step mean square is the integral of the squared base-step norm
with respect to the run law. -/
theorem baseStepMeanSquare_def
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) :
    run.baseStepMeanSquare k = ∫ ω, ‖run.baseStep k ω‖ ^ 2 ∂P := by
  -- Expose the proof-free moment definition.
  rfl

/-- A corrected prefix is pathwise admissible when every sample path keeps the
base-to-trial and trial-to-corrected segments in the regularity region at
each iteration before the horizon. -/
@[expose] def IsAdmissiblePrefix
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) : Prop :=
  ∀ k < K, ∀ ω, IsAdmissible h (run.point k ω) (run.baseStep k ω)

/-- Pathwise prefix admissibility is equivalent to admissibility of the corrected
transition at every index below the horizon on every sample path. -/
theorem isAdmissiblePrefix_iff
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) :
    run.IsAdmissiblePrefix K ↔
      ∀ k < K, ∀ ω, IsAdmissible h (run.point k ω) (run.baseStep k ω) := by
  -- Expose the proof-free pathwise-prefix predicate.
  rfl

/-- A pathwise admissible corrected prefix is almost surely admissible under
the run law. -/
theorem IsAdmissiblePrefix.isAE
    {run : StochasticRun h oracle P x₀ multiplier₀ params Q B b} {K : ℕ}
    (h_admissible : run.IsAdmissiblePrefix K) :
    run.IsAEAdmissiblePrefix K := by
  -- Rewrite through the owner API, then regard the pathwise certificate as an AE one.
  apply (isAEAdmissiblePrefix_iff run K).2
  filter_upwards [] with ω
  intro k hk
  exact (isAdmissible_iff h _ _).mp (h_admissible k hk ω)

/-- Fresh-batch adaptedness up to a horizon requires each batch to be independent
of the current and preceding points, current multiplier, and preceding raw
SPIDER estimate, with zero used for the estimate at the initial iteration. -/
@[expose] def HasFreshBatches
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) : Prop :=
  ∀ k < K, ProbabilityTheory.IndepFun
    (fun ω ↦
      (run.point k ω, run.point (k - 1) ω, run.multiplier k ω,
        if k = 0 then 0 else
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω))
    (fun ω i ↦ run.sample k i ω) P

/-- Fresh batches through the prefix are characterized by independence of each
entire batch from its pre-batch state at every index below the horizon. -/
theorem hasFreshBatches_iff
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) :
    run.HasFreshBatches K ↔ ∀ k < K, ProbabilityTheory.IndepFun
      (fun ω ↦
        (run.point k ω, run.point (k - 1) ω, run.multiplier k ω,
          if k = 0 then 0 else
            SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω))
      (fun ω i ↦ run.sample k i ω) P := by
  -- Expose the proof-free horizon-indexed adaptedness predicate.
  rfl

/-- The pre-batch independence law of a corrected stochastic run gives fresh
batches at every finite horizon. -/
theorem hasFreshBatches
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) :
    run.HasFreshBatches K := by
  -- Project the owner-stored independence certificate at each requested index.
  intro k _
  exact run.independent_preBatchState_sample k

omit [MeasurableSpace Ω] in
/-- The raw SPIDER estimate commutes with a common reindexing of the sample space
in both the point and sample families. -/
private lemma rawEstimate_comp_right
    (point : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (sample : ℕ → ℕ → Ω → Ξ) (redirect : Ω → Ω) (k : ℕ) (ω : Ω) :
    SPIDER.rawEstimate oracle
        (fun j ω' ↦ point j (redirect ω'))
        (fun j i ω' ↦ sample j i (redirect ω')) Q B b k ω =
      SPIDER.rawEstimate oracle point sample Q B b k (redirect ω) := by
  -- Follow the recursive estimator, with the update branch using the induction result.
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [SPIDER.rawEstimate]
      split
      · rfl
      · simp only [ih]

/-- A corrected stochastic run with an almost-surely admissible prefix has a
version admissible on every sample path through the same horizon. Its points,
multipliers, base steps, and gradient errors agree almost everywhere with the
original run at every index. -/
theorem IsAEAdmissiblePrefix.exists_pathwiseVersion
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) (h_admissible : run.IsAEAdmissiblePrefix K) :
    ∃ run' : StochasticRun h oracle P x₀ multiplier₀ params Q B b,
      run'.IsAdmissiblePrefix K ∧
      (∀ k, run'.point k =ᵐ[P] run.point k) ∧
      (∀ k, run'.multiplier k =ᵐ[P] run.multiplier k) ∧
      (∀ k, run'.baseStep k =ᵐ[P] run.baseStep k) ∧
      (∀ k, run'.gradientError k =ᵐ[P] run.gradientError k) := by
  classical
  -- Redirect exceptional sample paths to one path satisfying every prefix condition.
  let Good : Ω → Prop := fun ω ↦ ∀ k < K,
    IsAdmissible h (run.point k ω) (run.baseStep k ω)
  have hGoodAE : ∀ᵐ ω ∂P, Good ω := by
    filter_upwards [(isAEAdmissiblePrefix_iff run K).mp h_admissible] with ω hω
    intro k hk
    exact (isAdmissible_iff h _ _).mpr (hω k hk)
  obtain ⟨ω₀, hω₀⟩ := hGoodAE.exists
  let redirect : Ω → Ω := fun ω ↦ if Good ω then ω else ω₀
  have hredirectGood (ω : Ω) : Good (redirect ω) := by
    by_cases hω : Good ω
    · simp only [redirect, hω, ite_true]
    · simpa only [redirect, hω, ite_false] using hω₀
  have hredirectEq : ∀ᵐ ω ∂P, redirect ω = ω := by
    filter_upwards [hGoodAE] with ω hω
    simp only [redirect, hω, ite_true]
  let sample' : ℕ → ℕ → Ω → Ξ :=
    fun k i ω ↦ run.sample k i (redirect ω)
  let point' : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k ω ↦ run.point k (redirect ω)
  let multiplier' : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun k ω ↦ run.multiplier k (redirect ω)
  let baseStep' : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k ω ↦ run.baseStep k (redirect ω)
  -- Record simultaneous almost-everywhere equality for every redirected component.
  have hsampleAE (k i : ℕ) : sample' k i =ᵐ[P] run.sample k i := by
    filter_upwards [hredirectEq] with ω hω
    simp only [sample', hω]
  have hpointAE (k : ℕ) : point' k =ᵐ[P] run.point k := by
    filter_upwards [hredirectEq] with ω hω
    simp only [point', hω]
  have hmultiplierAE (k : ℕ) : multiplier' k =ᵐ[P] run.multiplier k := by
    filter_upwards [hredirectEq] with ω hω
    simp only [multiplier', hω]
  have hbaseStepAE (k : ℕ) : baseStep' k =ᵐ[P] run.baseStep k := by
    filter_upwards [hredirectEq] with ω hω
    simp only [baseStep', hω]
  -- Normalize the redirected recursive estimator once for measurability and independence.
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
      IsMinOn (LALM.stepModelWithGradient c
        (SPIDER.estimate h.gradientBound oracle point' sample' Q B b k ω)
        params.rho params.beta (point' k ω) (multiplier' k ω))
          Set.univ (baseStep' k ω) := by
    simpa only [point', multiplier', baseStep', SPIDER.estimate_apply, hraw] using
      run.minimizes_baseStep k (redirect ω)
  -- Reassemble a corrected run whose stochastic laws agree almost everywhere.
  let run' : StochasticRun h oracle P x₀ multiplier₀ params Q B b :=
    { sample := sample'
      point := point'
      multiplier := multiplier'
      baseStep := baseStep'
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
      aemeasurable_baseStep := fun k ↦
        (run.aemeasurable_baseStep k).congr (hbaseStepAE k).symm
      point_zero := fun ω ↦ run.point_zero (redirect ω)
      multiplier_zero := fun ω ↦ run.multiplier_zero (redirect ω)
      minimizes_baseStep := hminimizes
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
  -- Package pathwise admissibility with all componentwise transport facts.
  refine ⟨run', ?_, ?_, ?_, ?_, hgradientErrorAE⟩
  · intro k hk ω
    exact hredirectGood ω k hk
  · intro k
    exact hpointAE k
  · intro k
    exact hmultiplierAE k
  · intro k
    exact hbaseStepAE k

end LALM.Correction.StochasticRun

end
