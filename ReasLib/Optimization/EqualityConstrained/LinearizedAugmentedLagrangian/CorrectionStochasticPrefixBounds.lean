/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStepBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticRun
import ReasLib.Analysis.InnerProductSpace.OperatorBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Prefix bounds for stochastic correction runs

A pathwise bound on past multipliers controls the effective multiplier. Together
with clipping and regularity of the current point, it bounds the base-step norm by
the correction radius. An admissible step within that radius propagates the
multiplier bound, giving bounds on every base step before the horizon and on the
multipliers through the horizon. These estimates also yield integrability of the
squared base-step norm and squared clipped-gradient error before the horizon.
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

namespace StochasticRun

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+}

/-- A pathwise multiplier bound through the current iteration bounds the effective
multiplier by three times the multiplier bound. -/
lemma normEffectiveMultiplier_le
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hMultiplier : ∀ j ≤ k, ‖run.multiplier j ω‖ ≤ params.multiplierBound) :
    ‖run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)‖ ≤
      3 * (params.multiplierBound : ℝ) := by
  cases k with
  | zero =>
      -- Initialization is controlled by the two defining parameter bounds.
      rw [run.multiplier_zero, run.point_zero]
      calc
        ‖multiplier₀ + (params.rho : ℝ) • c x₀‖ ≤
            ‖multiplier₀‖ + ‖(params.rho : ℝ) • c x₀‖ := norm_add_le _ _
        _ = ‖multiplier₀‖ + params.rho * ‖c x₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos params.spec.1.2.2.1]
        _ ≤ 3 * params.multiplierBound := by
          have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
          linarith [params.norm_multiplier₀_le, params.initialResidual_le]
  | succ k =>
      -- The corrected update rewrites the effective multiplier as `2 λ_(k+1) - λ_k`.
      have hupdate :
          run.multiplier (k + 1) ω = run.multiplier k ω +
            (params.rho : ℝ) • c (run.point (k + 1) ω) := by
        rw [run.multiplier_succ, nextMultiplier_def, ← run.point_succ]
      have heffective :
          run.multiplier (k + 1) ω +
              (params.rho : ℝ) • c (run.point (k + 1) ω) =
            (2 : ℝ) • run.multiplier (k + 1) ω - run.multiplier k ω := by
        rw [hupdate]
        module
      rw [heffective]
      calc
        ‖(2 : ℝ) • run.multiplier (k + 1) ω - run.multiplier k ω‖ ≤
            ‖(2 : ℝ) • run.multiplier (k + 1) ω‖ +
              ‖run.multiplier k ω‖ := norm_sub_le _ _
        _ = 2 * ‖run.multiplier (k + 1) ω‖ + ‖run.multiplier k ω‖ := by
          rw [norm_smul, Real.norm_ofNat]
        _ ≤ 3 * params.multiplierBound := by
          have hnext := hMultiplier (k + 1) (Nat.le_refl _)
          have hprevious := hMultiplier k (Nat.le_succ k)
          have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
          linarith

/-- At a point in the regularity region, clipping and the effective multiplier bound
keep the corrected stochastic base step within the step radius. -/
lemma normBaseStep_le_of_normEffectiveMultiplier_le
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) (hx : run.point k ω ∈ h.region)
    (heffective :
      ‖run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)‖ ≤
        3 * params.multiplierBound) :
    ‖run.baseStep k ω‖ ≤ params.delta := by
  -- Rearrange corrected stochastic model optimality into the damped normal equation.
  have hoptimal := LALM.stepModelWithGradientOptimality c
    (SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω)
    params.rho params.beta (run.point k ω) (run.multiplier k ω)
    (run.baseStep k ω) (run.minimizes_baseStep k ω)
  rw [← run.gradientEstimate_apply] at hoptimal
  have hequation :
      (params.beta : ℝ) • run.baseStep k ω +
          (params.rho : ℝ) • (fderiv ℝ c (run.point k ω)).adjoint
            (fderiv ℝ c (run.point k ω) (run.baseStep k ω)) =
        -run.gradientEstimate k ω -
          (fderiv ℝ c (run.point k ω)).adjoint
            (run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)) := by
    simp only [EqualityConstrained.constraintGradient_def, map_add, map_smul] at hoptimal ⊢
    linear_combination (norm := module) hoptimal
  have hβ : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hρ : 0 ≤ (params.rho : ℝ) := params.spec.1.2.2.1.le
  have hestimate := ContinuousLinearMap.norm_le_of_dampedNormalEquation
    (fderiv ℝ c (run.point k ω)) hβ hρ (NNReal.coe_pos.2 h.licqModulus_pos)
    (by simpa only [EqualityConstrained.constraintGradient_def] using
      h.licqLowerBound (run.point k ω) hx)
    (run.baseStep k ω)
    (run.gradientEstimate k ω)
    (run.multiplier k ω + params.rho • c (run.point k ω)) hequation
  -- Clipping supplies the bounded-gradient input required by the parameter choice.
  have hgradient : ‖run.gradientEstimate k ω‖ ≤ h.gradientBound := by
    rw [run.gradientEstimate_apply, SPIDER.estimate_apply]
    exact SPIDER.norm_clip_le h.gradientBound _
  have hoperator :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k ω))‖ ≤
        h.constraintGradientBound := by
    simpa only [EqualityConstrained.constraintGradient_def] using
      h.norm_constraintGradient_le (run.point k ω) hx
  have hdenom :
      0 < (params.beta : ℝ) + params.rho * (h.licqModulus : ℝ) ^ 2 := by
    exact add_pos_of_pos_of_nonneg hβ
      (mul_nonneg hρ (sq_nonneg (h.licqModulus : ℝ)))
  have hgradientTerm :
      ‖run.gradientEstimate k ω‖ / params.beta ≤ h.gradientBound / params.beta :=
    (div_le_div_iff_of_pos_right hβ).2 hgradient
  have hproduct :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k ω))‖ *
          ‖run.multiplier k ω + params.rho • c (run.point k ω)‖ ≤
        h.constraintGradientBound * (3 * params.multiplierBound) :=
    mul_le_mul hoperator heffective (norm_nonneg _)
      (NNReal.coe_nonneg h.constraintGradientBound)
  have hconstraintTerm :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k ω))‖ *
          ‖run.multiplier k ω + params.rho • c (run.point k ω)‖ /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) ≤
        3 * h.constraintGradientBound * params.multiplierBound /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := by
    rw [div_le_div_iff_of_pos_right hdenom]
    nlinarith
  calc
    ‖run.baseStep k ω‖ ≤
        ‖run.gradientEstimate k ω‖ / params.beta +
          ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k ω))‖ *
            ‖run.multiplier k ω + params.rho • c (run.point k ω)‖ /
              (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := hestimate
    _ ≤ h.gradientBound / params.beta +
        3 * h.constraintGradientBound * params.multiplierBound /
          (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) :=
      add_le_add hgradientTerm hconstraintTerm
    _ ≤ params.delta := params.comparisonBound_le

/-- An admissible corrected stochastic base step within the step radius propagates
the multiplier bound to the next iteration. -/
lemma normMultiplier_succ_le_of_normBaseStep_le
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hadm : IsAdmissible h (run.point k ω) (run.baseStep k ω))
    (hstep : ‖run.baseStep k ω‖ ≤ params.delta) :
    ‖run.multiplier (k + 1) ω‖ ≤ params.multiplierBound := by
  -- Apply the normalized next-multiplier bound and then use LICQ.
  have hx := base_mem_region h (run.point k ω) (run.baseStep k ω) hadm
  have hgradient : ‖run.gradientEstimate k ω‖ ≤ h.gradientBound := by
    rw [run.gradientEstimate_apply, SPIDER.estimate_apply]
    exact SPIDER.norm_clip_le h.gradientBound _
  have hminimizes :
      IsMinOn (LALM.stepModelWithGradient c (run.gradientEstimate k ω)
        params.rho params.beta (run.point k ω) (run.multiplier k ω))
        Set.univ (run.baseStep k ω) := by
    simpa only [run.gradientEstimate_apply] using run.minimizes_baseStep k ω
  have hnormalBound := normConstraintGradient_nextMultiplier_le h params
    (run.gradientEstimate k ω) (run.point k ω) (run.multiplier k ω)
    (run.baseStep k ω) hminimizes hadm hstep hgradient
  rw [← run.multiplier_succ k ω] at hnormalBound
  have hlicq := h.licqLowerBound (run.point k ω) hx (run.multiplier (k + 1) ω)
  have hscaled :
      (h.licqModulus : ℝ) * ‖run.multiplier (k + 1) ω‖ ≤
        h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            (params.delta : ℝ) ^ 2 := hlicq.trans hnormalBound
  have hquotient :
      ‖run.multiplier (k + 1) ω‖ ≤
        (h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            (params.delta : ℝ) ^ 2) / h.licqModulus := by
    rw [le_div_iff₀ (NNReal.coe_pos.2 h.licqModulus_pos)]
    simpa only [mul_comm] using hscaled
  exact hquotient.trans params.parameterBound_le

/-- A pathwise admissible corrected prefix bounds the base steps before the horizon
and the multipliers through the horizon. -/
theorem admissiblePrefix_normBounds
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (N : ℕ) (h_admissible : run.IsAdmissiblePrefix N) :
    (∀ k < N, ∀ ω, ‖run.baseStep k ω‖ ≤ params.delta) ∧
      (∀ k ≤ N, ∀ ω, ‖run.multiplier k ω‖ ≤ params.multiplierBound) := by
  -- Induct on completed iterations while carrying the mutually supporting bounds.
  induction N with
  | zero =>
      constructor
      · intro k hk
        omega
      · intro k hk ω
        have hkzero : k = 0 := by omega
        subst k
        rw [run.multiplier_zero]
        exact params.norm_multiplier₀_le
  | succ N ih =>
      have htransitions := (run.isAdmissiblePrefix_iff (N + 1)).1 h_admissible
      have hprefix : run.IsAdmissiblePrefix N :=
        (run.isAdmissiblePrefix_iff N).2 fun j hj ω ↦
          htransitions j (Nat.lt_succ_of_lt hj) ω
      have hbounds := ih hprefix
      have hnewStep (ω : Ω) : ‖run.baseStep N ω‖ ≤ params.delta := by
        have hadm := htransitions N (Nat.lt_succ_self N) ω
        have hx := base_mem_region h (run.point N ω) (run.baseStep N ω) hadm
        have heffective := run.normEffectiveMultiplier_le N ω
          (fun j hj ↦ hbounds.2 j hj ω)
        exact run.normBaseStep_le_of_normEffectiveMultiplier_le N ω hx heffective
      have hnewMultiplier (ω : Ω) :
          ‖run.multiplier (N + 1) ω‖ ≤ params.multiplierBound := by
        exact run.normMultiplier_succ_le_of_normBaseStep_le N ω
          (htransitions N (Nat.lt_succ_self N) ω) (hnewStep ω)
      constructor
      · intro k hk ω
        by_cases hkold : k < N
        · exact hbounds.1 k hkold ω
        · have hkeq : k = N := by omega
          simpa only [hkeq] using hnewStep ω
      · intro k hk ω
        by_cases hkold : k ≤ N
        · exact hbounds.2 k hkold ω
        · have hkeq : k = N + 1 := by omega
          simpa only [hkeq] using hnewMultiplier ω

/-- On a pathwise admissible corrected prefix, the squared norm of each base step
before the horizon is integrable. -/
theorem integrable_baseStepSquare
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N) (hk : k < N) :
    Integrable (fun ω ↦ ‖run.baseStep k ω‖ ^ 2) P := by
  -- Combine AE measurability with the uniform prefix bound and finite measure.
  have hsquareMeasurable :
      AEStronglyMeasurable (fun ω ↦ ‖run.baseStep k ω‖ ^ 2) P :=
    ((run.aemeasurable_baseStep k).norm.pow_const 2).aestronglyMeasurable
  have hstep := (run.admissiblePrefix_normBounds N h_admissible).1 k hk
  have hbound (ω : Ω) :
      ‖(‖run.baseStep k ω‖ ^ 2 : ℝ)‖ ≤ (params.delta : ℝ) ^ 2 := by
    have hsquare := (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 (hstep ω)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsquare
  exact Integrable.mono' (integrable_const _) hsquareMeasurable (ae_of_all P hbound)

/-- On a pathwise admissible corrected prefix, the squared norm of the clipped
gradient estimate minus the true gradient is integrable before the horizon. -/
theorem integrable_gradientErrorSquare
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N) (hk : k < N) :
    Integrable (fun ω ↦ ‖run.gradientError k ω‖ ^ 2) P := by
  -- Establish measurability of clipping and use the regularity-region gradient extension.
  have hclipMeasurable : Measurable (SPIDER.clip h.gradientBound :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    SPIDER.measurable_clip h.gradientBound
  have hestimate : AEMeasurable (run.gradientEstimate k) P := by
    have hcomposed := hclipMeasurable.comp_aemeasurable
      (run.aemeasurable_rawEstimate k)
    have hestimateEq :
        run.gradientEstimate k =
          SPIDER.clip h.gradientBound ∘
            SPIDER.rawEstimate oracle run.point run.sample Q B b k := by
      funext ω
      rw [run.gradientEstimate_apply, SPIDER.estimate_apply]
      rfl
    rw [hestimateEq]
    exact hcomposed
  have hgradientExtension :
      AEMeasurable (fun ω ↦ h.objectiveGradientExtension (run.point k ω)) P :=
    h.measurable_objectiveGradientExtension.comp_aemeasurable
      (run.aemeasurable_point k)
  have hgradient :
      AEMeasurable (fun ω ↦ gradient f (run.point k ω)) P := by
    apply hgradientExtension.congr
    apply ae_of_all
    intro ω
    have hadm := (run.isAdmissiblePrefix_iff N).mp h_admissible k hk ω
    have hx := base_mem_region h (run.point k ω) (run.baseStep k ω) hadm
    exact h.objectiveGradientExtension_eq hx
  have herror : AEMeasurable (run.gradientError k) P := by
    have herrorEq :
        run.gradientError k =
          fun ω ↦ run.gradientEstimate k ω - gradient f (run.point k ω) := by
      funext ω
      exact run.gradientError_apply k ω
    rw [herrorEq]
    exact hestimate.sub hgradient
  have hsquareMeasurable :
      AEStronglyMeasurable (fun ω ↦ ‖run.gradientError k ω‖ ^ 2) P :=
    (herror.norm.pow_const 2).aestronglyMeasurable
  -- Prefix admissibility bounds both summands of the gradient error uniformly.
  have hbound (ω : Ω) :
      ‖(‖run.gradientError k ω‖ ^ 2 : ℝ)‖ ≤
        (2 * (h.gradientBound : ℝ)) ^ 2 := by
    have hadm := (run.isAdmissiblePrefix_iff N).mp h_admissible k hk ω
    have hx := base_mem_region h (run.point k ω) (run.baseStep k ω) hadm
    have hestimateNorm : ‖run.gradientEstimate k ω‖ ≤ h.gradientBound := by
      rw [run.gradientEstimate_apply, SPIDER.estimate_apply]
      exact SPIDER.norm_clip_le h.gradientBound _
    have hgradientNorm : ‖gradient f (run.point k ω)‖ ≤ h.gradientBound :=
      h.norm_gradient_le _ hx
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
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsquare
  exact Integrable.mono' (integrable_const _)
    hsquareMeasurable (ae_of_all P hbound)

end StochasticRun

end LALM.Correction

end
