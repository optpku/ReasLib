/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Localization
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticPrefixBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticComplexity
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localization of stochastic linearized augmented Lagrangian runs

The localization sublevel bounds the objective by a confidence-dependent
threshold and the constraint norm by twice the multiplier bound divided by
the penalty. A localization set contains this sublevel and has a closed
step-radius neighborhood inside the regularity region.

The exit time is the first visit to the complement from iteration one onward.
On a surviving prefix, the next step segment stays in the regularity region
and the step and constraint norms are bounded. Integrating squared steps and
gradient errors over their survival events defines the corresponding stopped
energies.
-/

public section

open MeasureTheory
open scoped BigOperators NNReal

namespace LALM.StochasticRun.Localization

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

section

variable {Param : Type*} {coeff : PositivePenaltyParameters Param}
variable {params : Param} {Q B b : ℕ+}

/-- The survival events of a trajectory decrease with the horizon. -/
theorem survivalEvent_antitone
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) {j k : ℕ} (hjk : j ≤ k) :
    survivalEvent run X k ⊆ survivalEvent run X j :=
  ProbabilityTheory.survivalEvent_antitone run.point X 1 hjk

/-- A measurable localization set gives a null-measurable trajectory survival event. -/
theorem nullMeasurableSet_survivalEvent
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) (K : ℕ) :
    NullMeasurableSet (survivalEvent run X K) ℙ :=
  ProbabilityTheory.nullMeasurableSet_survivalEvent run.point X hX 1 K
    (fun j _ ↦ run.aemeasurable_point j)

/-- The squared projected-gradient error is integrable on any null-measurable
event on which the current points belong to the regularity region. -/
theorem integrableOn_gradientError_sq_of_points_mem
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (s : Set Ω) (hs : NullMeasurableSet s ℙ) (k : ℕ)
    (hpoints : ∀ ω ∈ s, run.point k ω ∈ h.region) :
    IntegrableOn (fun ω ↦ ‖run.gradientError k ω‖ ^ 2)
      s ℙ := by
  have hestimate : AEMeasurable (run.gradientEstimate k) ℙ := by
    have hcomposed := (SPIDER.measurable_clip h.gradientBound).comp_aemeasurable
      (run.aemeasurable_rawEstimate k)
    have hestimateEq :
        run.gradientEstimate k =
          SPIDER.clip h.gradientBound ∘
            SPIDER.rawEstimate oracle run.point run.sample Q B b k := by
      funext ω
      simp only [run.gradientEstimate_apply, SPIDER.estimate_apply, Function.comp_apply]
    rw [hestimateEq]
    exact hcomposed
  have hgradientExtension :
      AEMeasurable
        (fun ω ↦ h.objectiveGradientExtension (run.point k ω))
        (ℙ.restrict s) :=
    (h.measurable_objectiveGradientExtension.comp_aemeasurable
      (run.aemeasurable_point k)).restrict
  have hgradient :
      AEMeasurable (fun ω ↦ gradient f (run.point k ω))
        (ℙ.restrict s) := by
    apply hgradientExtension.congr
    filter_upwards
      [ae_restrict_mem₀ hs]
      with ω hω
    exact h.objectiveGradientExtension_eq (hpoints ω hω)
  have herror : AEMeasurable (run.gradientError k)
      (ℙ.restrict s) := by
    have herrorEq :
        run.gradientError k =
          fun ω ↦ run.gradientEstimate k ω - gradient f (run.point k ω) := by
      funext ω
      exact run.gradientError_apply k ω
    rw [herrorEq]
    exact hestimate.restrict.sub hgradient
  have hsquareMeasurable :
      AEStronglyMeasurable (fun ω ↦ ‖run.gradientError k ω‖ ^ 2)
        (ℙ.restrict s) :=
    (herror.norm.pow_const 2).aestronglyMeasurable
  let C : ℝ := (2 * (h.gradientBound : ℝ)) ^ 2
  have hbound (ω : Ω) (hω : ω ∈ s) :
      ‖(‖run.gradientError k ω‖ ^ 2 : ℝ)‖ ≤ C := by
    have hestimateNorm : ‖run.gradientEstimate k ω‖ ≤ h.gradientBound := by
      rw [run.gradientEstimate_apply, SPIDER.estimate_apply]
      exact SPIDER.norm_clip_le h.gradientBound _
    have hgradientNorm : ‖gradient f (run.point k ω)‖ ≤ h.gradientBound :=
      h.norm_gradient_le _ (hpoints ω hω)
    have herrorNorm :
        ‖run.gradientError k ω‖ ≤ 2 * (h.gradientBound : ℝ) := by
      rw [run.gradientError_apply]
      calc
        ‖run.gradientEstimate k ω - gradient f (run.point k ω)‖ ≤
            ‖run.gradientEstimate k ω‖ + ‖gradient f (run.point k ω)‖ :=
          norm_sub_le _ _
        _ ≤ 2 * (h.gradientBound : ℝ) := by linarith
    have hclipBoundNonneg : 0 ≤ 2 * (h.gradientBound : ℝ) := by positivity
    have hsquare :=
      (sq_le_sq₀ (norm_nonneg _) hclipBoundNonneg).2 herrorNorm
    simpa only [C, Real.norm_of_nonneg (sq_nonneg _)] using hsquare
  have hboundAE :
      ∀ᵐ ω ∂ℙ.restrict s,
        ‖(‖run.gradientError k ω‖ ^ 2 : ℝ)‖ ≤ C := by
    filter_upwards
      [ae_restrict_mem₀ hs]
      with ω hω
    exact hbound ω hω
  have hconst : Integrable (fun _ : Ω ↦ C)
      (ℙ.restrict s) := integrable_const C
  exact Integrable.mono' hconst hsquareMeasurable hboundAE

/-- The expected active-step energy accumulated before exit. -/
@[expose] noncomputable def stoppedStepEnergy
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K,
    ∫ ω in survivalEvent run X k, ‖run.step k ω‖ ^ 2 ∂ℙ

/-- The expected active estimator-error energy accumulated before exit. -/
@[expose] noncomputable def stoppedErrorEnergy
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K,
    ∫ ω in survivalEvent run X k, ‖run.gradientError k ω‖ ^ 2 ∂ℙ

/-- The accumulated expected active-step energy is nonnegative. -/
theorem stoppedStepEnergy_nonneg
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    0 ≤ stoppedStepEnergy run X K := by
  rw [stoppedStepEnergy]
  exact Finset.sum_nonneg fun k _hk ↦ integral_nonneg fun ω ↦ sq_nonneg _

/-- The accumulated expected active estimator-error energy is nonnegative. -/
theorem stoppedErrorEnergy_nonneg
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    0 ≤ stoppedErrorEnergy run X K := by
  rw [stoppedErrorEnergy]
  exact Finset.sum_nonneg fun k _hk ↦ integral_nonneg fun ω ↦ sq_nonneg _

end

section

variable {params : _root_.LALM.Parameters h x₀ multiplier₀} {Q B b : ℕ+}

/-- If every point used by a finite prefix lies in a set whose closed step-radius
thickening is contained in the regularity region, the prefix has admissible
segments, bounded steps, and bounded multipliers through its endpoint. -/
theorem prefixBounds_of_points_mem_of_cthickening_subset
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (h_region : Metric.cthickening params.delta X ⊆ h.region)
    (ω : Ω) (N : ℕ)
    (hpoints : ∀ j < N, run.point j ω ∈ X) :
    (∀ j < N,
        segment ℝ (run.point j ω) (run.point (j + 1) ω) ⊆ h.region) ∧
      (∀ j < N, ‖run.step j ω‖ ≤ params.delta) ∧
      (∀ j ≤ N, ‖run.multiplier j ω‖ ≤ params.multiplierBound) := by
  induction N with
  | zero =>
      constructor
      · intro j hj
        omega
      · constructor
        · intro j hj
          omega
        · intro j hj
          have hj_zero : j = 0 := by omega
          subst j
          rw [run.multiplier_zero]
          exact params.norm_multiplier₀_le
  | succ N ih =>
      have hpointsPrev : ∀ j < N, run.point j ω ∈ X := by
        intro j hj
        exact hpoints j (by omega)
      have hprev := ih hpointsPrev
      have hpointX : run.point N ω ∈ X := hpoints N (Nat.lt_succ_self N)
      have hpointRegion : run.point N ω ∈ h.region :=
        h_region
          (Metric.self_subset_cthickening X hpointX)
      have heffective := run.norm_effectiveMultiplier_le N ω hprev.2.2
      have hstep :=
        run.norm_step_le_of_norm_effectiveMultiplier_le N ω hpointRegion heffective
      have hstepDistance :
          dist (run.point N ω) (run.point (N + 1) ω) ≤ params.delta := by
        calc
          dist (run.point N ω) (run.point (N + 1) ω) =
              dist (run.point (N + 1) ω) (run.point N ω) := dist_comm _ _
          _ = ‖run.step N ω‖ := by
            rw [run.point_succ, dist_eq_norm, add_sub_cancel_left]
          _ ≤ params.delta := hstep
      have hsegment :
          segment ℝ (run.point N ω) (run.point (N + 1) ω) ⊆ h.region := by
        intro y hy
        apply h_region
        apply Metric.mem_cthickening_of_dist_le y (run.point N ω) params.delta X hpointX
        exact (Metric.mem_closedBall.mp
          (segment_subset_closedBall_left
            (run.point N ω) (run.point (N + 1) ω) hy)).trans hstepDistance
      have hnewMultiplier :=
        run.norm_multiplier_succ_le_of_norm_step_le N ω hsegment hstep
      constructor
      · intro j hj
        by_cases hj_old : j < N
        · exact hprev.1 j hj_old
        · have hj_eq : j = N := by omega
          simpa only [hj_eq] using hsegment
      · constructor
        · intro j hj
          by_cases hj_old : j < N
          · exact hprev.2.1 j hj_old
          · have hj_eq : j = N := by omega
            simpa only [hj_eq] using hstep
        · intro j hj
          by_cases hj_old : j ≤ N
          · exact hprev.2.2 j hj_old
          · have hj_eq : j = N + 1 := by omega
            simpa only [hj_eq] using hnewMultiplier

/-- Survival through iteration `k` supplies the pathwise bounds needed for the
active step at iteration `k`. -/
theorem prefixBounds_of_survival
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : Metric.cthickening params.delta X ⊆ h.region)
    (ω : Ω) (k : ℕ) (hω : ω ∈ survivalEvent run X k) :
    (∀ j < k + 1,
        segment ℝ (run.point j ω) (run.point (j + 1) ω) ⊆ h.region) ∧
      (∀ j < k + 1, ‖run.step j ω‖ ≤ params.delta) ∧
      (∀ j ≤ k + 1, ‖run.multiplier j ω‖ ≤ params.multiplierBound) := by
  apply prefixBounds_of_points_mem_of_cthickening_subset run X h_region ω (k + 1)
  intro j hj
  by_cases hj_zero : j = 0
  · subst j
    simpa only [run.point_zero] using initial_mem
  · exact (mem_survivalEvent run X k ω).mp hω j
      ⟨Nat.one_le_iff_ne_zero.mpr hj_zero, by omega⟩

/-- On the active event at iteration `k`, the next step segment is admissible. -/
theorem segment_subset_of_survival
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : Metric.cthickening params.delta X ⊆ h.region)
    (ω : Ω) (k : ℕ) (hω : ω ∈ survivalEvent run X k) :
    segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region :=
  (prefixBounds_of_survival run X initial_mem h_region ω k hω).1 k (Nat.lt_succ_self k)

/-- On the active event at iteration `k`, the next primal step has norm at
most the localization radius. -/
theorem norm_step_le_of_survival
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : Metric.cthickening params.delta X ⊆ h.region)
    (ω : Ω) (k : ℕ) (hω : ω ∈ survivalEvent run X k) :
    ‖run.step k ω‖ ≤ params.delta :=
  (prefixBounds_of_survival run X initial_mem h_region ω k hω).2.1 k
    (Nat.lt_succ_self k)

/-- The multiplier bounds on a surviving prefix imply the feasibility bound
for every positive-index point at its endpoint. -/
theorem norm_constraint_le_of_survival
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : Metric.cthickening params.delta X ⊆ h.region)
    (ω : Ω) (k : ℕ) (hk : 1 ≤ k)
    (hω : ω ∈ survivalEvent run X (k - 1)) :
    ‖c (run.point k ω)‖ ≤ 2 * params.multiplierBound / params.rho := by
  obtain ⟨j, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hsurvival : ω ∈ survivalEvent run X j := by
    simpa using hω
  have hbounds := prefixBounds_of_survival run X initial_mem h_region ω j hsurvival
  have hprevious := hbounds.2.2 j (by omega)
  have hcurrent := hbounds.2.2 (j + 1) (by omega)
  have hresidualIdentity :
      (params.rho : ℝ) • c (run.point (j + 1) ω) =
        run.multiplier (j + 1) ω - run.multiplier j ω := by
    have hupdate :
        run.multiplier (j + 1) ω = run.multiplier j ω +
          (params.rho : ℝ) • c (run.point (j + 1) ω) :=
      run.multiplier_succ j ω
    rw [hupdate, add_sub_cancel_left]
  apply (le_div_iff₀ params.spec.1.2.2.1).2
  calc
    ‖c (run.point (j + 1) ω)‖ * params.rho =
        params.rho * ‖c (run.point (j + 1) ω)‖ := by ring
    _ = ‖(params.rho : ℝ) • c (run.point (j + 1) ω)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos params.spec.1.2.2.1]
    _ = ‖run.multiplier (j + 1) ω - run.multiplier j ω‖ :=
      congrArg norm hresidualIdentity
    _ ≤ ‖run.multiplier (j + 1) ω‖ + ‖run.multiplier j ω‖ := norm_sub_le _ _
    _ ≤ 2 * params.multiplierBound := by linarith

/-- The squared primal step is integrable on its survival event when the
localization set is measurable, contains the initial point, and has closed
step-radius thickening inside the regularity region. -/
theorem integrableOn_step_sq_of_survival
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : Metric.cthickening params.delta X ⊆ h.region) (k : ℕ) :
    IntegrableOn (fun ω ↦ ‖run.step k ω‖ ^ 2)
      (survivalEvent run X k) ℙ := by
  have hsquareMeasurable :
      AEStronglyMeasurable (fun ω ↦ ‖run.step k ω‖ ^ 2) ℙ :=
    ((run.aemeasurable_step k).norm.pow_const 2).aestronglyMeasurable
  let C : ℝ := (params.delta : ℝ) ^ 2
  have hbound (ω : Ω) (hω : ω ∈ survivalEvent run X k) :
      ‖(‖run.step k ω‖ ^ 2 : ℝ)‖ ≤ C := by
    have hstep := norm_step_le_of_survival run X initial_mem h_region ω k hω
    have hsquare :=
      (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg params.delta)).2 hstep
    simpa only [C, Real.norm_of_nonneg (sq_nonneg _)] using hsquare
  have hboundAE :
      ∀ᵐ ω ∂ℙ.restrict (survivalEvent run X k),
        ‖(‖run.step k ω‖ ^ 2 : ℝ)‖ ≤ C := by
    filter_upwards
      [ae_restrict_mem₀ (nullMeasurableSet_survivalEvent run X hX k)]
      with ω hω
    exact hbound ω hω
  have hconst : Integrable (fun _ : Ω ↦ C)
      (ℙ.restrict (survivalEvent run X k)) := integrable_const C
  exact Integrable.mono' hconst hsquareMeasurable.restrict hboundAE

end

section

variable {params : LALM.Parameters h x₀ multiplier₀} {Q B b : ℕ+}
variable {confidence : ℝ}

/-- The stochastic objective threshold
`H_st = H_det + 2 * C_eˢ * Aₑ / confidence`. -/
@[expose] noncomputable def objectiveBound
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (confidence : ℝ) : ℝ :=
  LALM.Localization.stochasticObjectiveBound (Base.deterministicObjectiveBound h params)
    (Base.lyapunovErrorConstant h params) (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params)) confidence

/-- The stochastic objective threshold adds the confidence-scaled error allowance to the deterministic bound. -/
theorem objectiveBound_def
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (confidence : ℝ) :
    objectiveBound h oracle params confidence =
      Base.deterministicObjectiveBound h params +
        2 * Base.lyapunovErrorConstant h params * StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          confidence :=
  LALM.Localization.stochasticObjectiveBound_def (Base.deterministicObjectiveBound h params)
    (Base.lyapunovErrorConstant h params) (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params)) confidence

/-- The stochastic objective--feasibility localization set at the
confidence-dependent threshold. -/
@[expose] def sublevel
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (confidence : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  LALM.Localization.sublevel f c (objectiveBound h oracle params confidence)
    params.rho params.multiplierBound

/-- Membership in the stochastic localization set is the conjunction of the
confidence-dependent objective and feasibility bounds. -/
@[simp] theorem mem_sublevel
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (confidence : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ sublevel h oracle params confidence ↔
      f x ≤ objectiveBound h oracle params confidence ∧
        ‖c x‖ ≤ 2 * params.multiplierBound / params.rho :=
  LALM.Localization.mem_sublevel f c (objectiveBound h oracle params confidence)
    params.rho params.multiplierBound x

/-- A stochastic localization set contains the confidence-dependent sublevel and its
closed step-neighborhood lies in the regularity region. -/
@[expose] def RegionCondition
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  LALM.Localization.BufferedRegion (sublevel h oracle params confidence) X h.region params.delta

/-- The stochastic region condition is exactly sublevel containment together
with containment of the closed `params.delta`-neighborhood in `h.region`. -/
theorem regionCondition_iff
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    RegionCondition h oracle params confidence X ↔
      sublevel h oracle params confidence ⊆ X ∧
        Metric.cthickening params.delta X ⊆ h.region :=
  LALM.Localization.bufferedRegion_iff (sublevel h oracle params confidence) X h.region params.delta

/-- Construct the stochastic region condition from sublevel and thickening containment. -/
theorem RegionCondition.of
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (h_sublevel : sublevel h oracle params confidence ⊆ X)
    (h_thickening : Metric.cthickening params.delta X ⊆ h.region) :
    RegionCondition h oracle params confidence X :=
  LALM.Localization.BufferedRegion.of h_sublevel h_thickening

/-- A stochastic localization region contains the confidence-dependent sublevel. -/
theorem RegionCondition.sublevel_subset
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (h_region : RegionCondition h oracle params confidence X) :
    sublevel h oracle params confidence ⊆ X :=
  LALM.Localization.BufferedRegion.inner_subset h_region

/-- The closed step-neighborhood of a stochastic localization region lies in
the regularity region. -/
theorem RegionCondition.thickening_subset
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (h_region : RegionCondition h oracle params confidence X) :
    Metric.cthickening params.delta X ⊆ h.region :=
  LALM.Localization.BufferedRegion.thickening_subset h_region

/-- The first time at or after iteration `1` when a stochastic run leaves `X`. -/
@[expose] noncomputable def exitTime
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter (run.point (coeff := Parameters.positivePenaltyParameters)) Xᶜ 1

/-- The localization exit time is the canonical hitting time of the complement of `X`. -/
theorem exitTime_def
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    exitTime run X =
      MeasureTheory.hittingAfter (run.point (coeff := Parameters.positivePenaltyParameters)) Xᶜ 1 :=
  rfl

/-- Exiting by `K` is equivalent to leaving `X` at some index from `1` through `K`. -/
theorem exitTime_le_iff
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (ω : Ω) (K : ℕ) :
    exitTime run X ω ≤ K ↔
      ∃ j ∈ Set.Icc 1 K, run.point (coeff := Parameters.positivePenaltyParameters) j ω ∉ X := by
  rw [exitTime_def]
  constructor
  · intro h_exit
    obtain ⟨j, hj, hpoint⟩ :=
      (MeasureTheory.hittingAfter_le_iff
        (u := run.point (coeff := Parameters.positivePenaltyParameters))
        (s := Xᶜ) (n := 1) (i := K) (ω := ω)).mp h_exit
    exact ⟨j, hj, hpoint⟩
  · rintro ⟨j, hj, hpoint⟩
    exact (MeasureTheory.hittingAfter_le_iff
      (u := run.point (coeff := Parameters.positivePenaltyParameters))
        (s := Xᶜ) (n := 1) (i := K) (ω := ω)).mpr
        ⟨j, hj, hpoint⟩

/-- If every point used by a finite prefix lies in the localization set, then
all its segments are admissible and its steps and multipliers satisfy the
uniform bounds of the initialized parameter certificate. -/
theorem prefixBounds_of_points_mem
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (N : ℕ)
    (hpoints : ∀ j < N, run.point j ω ∈ X) :
    (∀ j < N,
        segment ℝ (run.point j ω) (run.point (j + 1) ω) ⊆ h.region) ∧
      (∀ j < N, ‖run.step j ω‖ ≤ params.delta) ∧
      (∀ j ≤ N, ‖run.multiplier j ω‖ ≤ params.multiplierBound) :=
  prefixBounds_of_points_mem_of_cthickening_subset run
    X h_region.thickening_subset ω N hpoints

/-- Survival through iteration `k` supplies the pathwise bounds needed for the
active step at iteration `k`. -/
theorem preExitPrefixBounds
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (k : ℕ) (hω : ω ∈ survivalEvent run X k) :
    (∀ j < k + 1,
        segment ℝ (run.point j ω) (run.point (j + 1) ω) ⊆ h.region) ∧
      (∀ j < k + 1, ‖run.step j ω‖ ≤ params.delta) ∧
      (∀ j ≤ k + 1, ‖run.multiplier j ω‖ ≤ params.multiplierBound) :=
  prefixBounds_of_survival run
    X initial_mem h_region.thickening_subset ω k hω

/-- On the active event at iteration `k`, the next step segment is admissible. -/
theorem preExitSegment
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (k : ℕ) (hω : ω ∈ survivalEvent run X k) :
    segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region :=
  segment_subset_of_survival run
    X initial_mem h_region.thickening_subset ω k hω

/-- On the active event at iteration `k`, the next primal step has norm at
most the localization radius. -/
theorem preExitStepNorm_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (k : ℕ) (hω : ω ∈ survivalEvent run X k) :
    ‖run.step k ω‖ ≤ params.delta :=
  norm_step_le_of_survival run
    X initial_mem h_region.thickening_subset ω k hω

/-- The multiplier bounds on a surviving prefix imply the feasibility bound
for every positive-index point at its endpoint. -/
theorem constraintNorm_le_of_survival
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (k : ℕ) (hk : 1 ≤ k)
    (hω : ω ∈ survivalEvent run X (k - 1)) :
    ‖c (run.point k ω)‖ ≤ 2 * params.multiplierBound / params.rho :=
  norm_constraint_le_of_survival run
    X initial_mem h_region.thickening_subset ω k hk hω

/-- The squared primal step is integrable on the event
where its iteration is still active. -/
theorem integrableOn_stepSquare_preExit
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ) :
    IntegrableOn (fun ω ↦ ‖run.step k ω‖ ^ 2)
      (survivalEvent run X k) ℙ :=
  integrableOn_step_sq_of_survival run
    X hX initial_mem h_region.thickening_subset k

/-- The squared projected-gradient error is integrable on the event where its
iteration is still active. -/
theorem integrableOn_gradientErrorSquare_preExit
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ) :
    IntegrableOn (fun ω ↦ ‖run.gradientError k ω‖ ^ 2)
      (survivalEvent run X k) ℙ :=
  integrableOn_gradientError_sq_of_points_mem run (survivalEvent run X k)
    (nullMeasurableSet_survivalEvent run X hX k) k fun ω hω ↦
      preExitSegment run X initial_mem h_region ω k hω (left_mem_segment ℝ _ _)

end

end LALM.StochasticRun.Localization

end
