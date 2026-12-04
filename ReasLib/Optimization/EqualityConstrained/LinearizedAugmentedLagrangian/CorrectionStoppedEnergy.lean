/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticLocalization
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionPathEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stopped energies of a corrected stochastic run

The stopped base-step and gradient-error energies sum squared norms over
the finite horizon, integrating each term on the event that the run has
survived through that index. A measurable localization set containing the
initial point and satisfying the region condition gives integrability on
these survival events.

For a horizon of at least two, applying the pathwise energy estimate to
the active prefix and integrating bounds the stopped base-step energy by
the initial step allowance plus a multiple of the stopped error energy.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.Correction.StochasticRun.Localization

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀} {Q B b : ℕ+}
variable {confidence : ℝ}

/-- For measurable `X` satisfying the region condition and containing the initial
point, the squared corrected base-step norm is integrable on survival through `k`. -/
theorem integrableOn_baseStepSquare_preExit
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ) :
    IntegrableOn (fun ω ↦ ‖run.baseStep k ω‖ ^ 2)
      (survivalEvent run X k) P := by
  have hsquareMeasurable :
      AEStronglyMeasurable (fun ω ↦ ‖run.baseStep k ω‖ ^ 2) P :=
    ((run.aemeasurable_baseStep k).norm.pow_const 2).aestronglyMeasurable
  let C : ℝ := (params.delta : ℝ) ^ 2
  -- The pathwise invariant bounds the active square by the constant radius square.
  have hbound (ω : Ω) (hω : ω ∈ survivalEvent run X k) :
      ‖(‖run.baseStep k ω‖ ^ 2 : ℝ)‖ ≤ C := by
    have hstep := preExitBaseStepNorm_le run X initial_mem h_region ω k hω
    have hsquare :=
      (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg params.delta)).2 hstep
    simpa only [C, Real.norm_of_nonneg (sq_nonneg _)] using hsquare
  have hboundAE :
      ∀ᵐ ω ∂P.restrict (survivalEvent run X k),
        ‖(‖run.baseStep k ω‖ ^ 2 : ℝ)‖ ≤ C := by
    filter_upwards
      [ae_restrict_mem₀ (nullMeasurableSet_survivalEvent run X hX k)]
      with ω hω
    exact hbound ω hω
  have hconst : Integrable (fun _ : Ω ↦ C)
      (P.restrict (survivalEvent run X k)) := integrable_const C
  exact Integrable.mono' hconst hsquareMeasurable.restrict hboundAE

/-- For measurable `X` satisfying the region condition and containing the initial
point, the squared clipped gradient-estimation error is integrable on survival through `k`. -/
theorem integrableOn_gradientErrorSquare_preExit
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ) :
    IntegrableOn (fun ω ↦ ‖run.gradientError k ω‖ ^ 2)
      (survivalEvent run X k) P := by
  have hestimate : AEMeasurable (run.gradientEstimate k) P := by
    have hcomposed := (SPIDER.measurable_clip h.gradientBound).comp_aemeasurable
      (run.aemeasurable_rawEstimate k)
    have hestimateEq :
        run.gradientEstimate k =
          SPIDER.clip h.gradientBound ∘
            SPIDER.rawEstimate oracle run.point run.sample Q B b k := by
      funext ω
      simp only [Function.comp_apply, run.gradientEstimate_apply, SPIDER.estimate_apply]
    rw [hestimateEq]
    exact hcomposed
  have hgradientExtension :
      AEMeasurable
        (fun ω ↦ h.objectiveGradientExtension (run.point k ω))
        (P.restrict (survivalEvent run X k)) :=
    (h.measurable_objectiveGradientExtension.comp_aemeasurable
      (run.aemeasurable_point k)).restrict
  have hgradient :
      AEMeasurable (fun ω ↦ gradient f (run.point k ω))
        (P.restrict (survivalEvent run X k)) := by
    apply hgradientExtension.congr
    filter_upwards
      [ae_restrict_mem₀ (nullMeasurableSet_survivalEvent run X hX k)]
      with ω hω
    have hadmissible := preExitAdmissible run X initial_mem h_region ω k hω
    have hx : run.point k ω ∈ h.region :=
      base_mem_region h (run.point k ω) (run.baseStep k ω) hadmissible
    exact h.objectiveGradientExtension_eq hx
  have herror : AEMeasurable (run.gradientError k)
      (P.restrict (survivalEvent run X k)) := by
    have herrorEq :
        run.gradientError k =
          fun ω ↦ run.gradientEstimate k ω - gradient f (run.point k ω) := by
      funext ω
      exact run.gradientError_apply k ω
    rw [herrorEq]
    exact hestimate.restrict.sub hgradient
  have hsquareMeasurable :
      AEStronglyMeasurable (fun ω ↦ ‖run.gradientError k ω‖ ^ 2)
        (P.restrict (survivalEvent run X k)) :=
    (herror.norm.pow_const 2).aestronglyMeasurable
  let C : ℝ := (2 * (h.gradientBound : ℝ)) ^ 2
  -- Admissibility bounds the true gradient, while clipping bounds the estimate.
  have hbound (ω : Ω) (hω : ω ∈ survivalEvent run X k) :
      ‖(‖run.gradientError k ω‖ ^ 2 : ℝ)‖ ≤ C := by
    have hadmissible := preExitAdmissible run X initial_mem h_region ω k hω
    have hx : run.point k ω ∈ h.region :=
      base_mem_region h (run.point k ω) (run.baseStep k ω) hadmissible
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
    simpa only [C, Real.norm_of_nonneg (sq_nonneg _)] using hsquare
  have hboundAE :
      ∀ᵐ ω ∂P.restrict (survivalEvent run X k),
        ‖(‖run.gradientError k ω‖ ^ 2 : ℝ)‖ ≤ C := by
    filter_upwards
      [ae_restrict_mem₀ (nullMeasurableSet_survivalEvent run X hX k)]
      with ω hω
    exact hbound ω hω
  have hconst : Integrable (fun _ : Ω ↦ C)
      (P.restrict (survivalEvent run X k)) := integrable_const C
  exact Integrable.mono' hconst hsquareMeasurable hboundAE

/-- The sum over indices below `K` of expected squared corrected base-step norms,
with each summand restricted to survival through its own index. -/
@[expose] noncomputable def stoppedBaseStepEnergy
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K,
    ∫ ω in survivalEvent run X k, ‖run.baseStep k ω‖ ^ 2 ∂P

/-- Stopped corrected base-step energy exposes its
finite sum of restricted integrals. -/
theorem stoppedBaseStepEnergy_def
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    stoppedBaseStepEnergy run X K =
      ∑ k ∈ Finset.range K,
        ∫ omega in survivalEvent run X k, ‖run.baseStep k omega‖ ^ 2 ∂P := by
  -- Expose the proof-free stopped base-step energy definition once.
  rfl

/-- The sum over indices below `K` of expected squared corrected gradient-estimation
errors, with each summand restricted to survival through its own index. -/
@[expose] noncomputable def stoppedGradientErrorEnergy
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K,
    ∫ ω in survivalEvent run X k, ‖run.gradientError k ω‖ ^ 2 ∂P

/-- Stopped corrected estimator-error energy exposes
its finite sum of restricted integrals. -/
theorem stoppedGradientErrorEnergy_def
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    stoppedGradientErrorEnergy run X K =
      ∑ k ∈ Finset.range K,
        ∫ omega in survivalEvent run X k, ‖run.gradientError k omega‖ ^ 2 ∂P := by
  -- Expose the proof-free stopped estimator-error energy definition once.
  rfl

/-- Stopped corrected base-step energy is
nonnegative. -/
theorem stoppedBaseStepEnergy_nonneg
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    0 ≤ stoppedBaseStepEnergy run X K := by
  -- Sum the pointwise nonnegative squared-norm integrals.
  rw [stoppedBaseStepEnergy]
  exact Finset.sum_nonneg fun k _hk ↦ integral_nonneg fun ω ↦ sq_nonneg _

/-- Stopped corrected estimator-error energy is
nonnegative. -/
theorem stoppedGradientErrorEnergy_nonneg
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    0 ≤ stoppedGradientErrorEnergy run X K := by
  -- Sum the pointwise nonnegative squared-norm integrals.
  rw [stoppedGradientErrorEnergy]
  exact Finset.sum_nonneg fun k _hk ↦ integral_nonneg fun ω ↦ sq_nonneg _

/-- If the initial point belongs to the localization set and the region condition
holds, then on each sample path the sum of squared corrected base-step norms
before exit and below the horizon is bounded by the initial step allowance plus
the error step constant times the corresponding sum of squared gradient-estimation
errors, for a horizon of at least two. -/
private lemma activeBaseStepEnergy_le
    (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X) (omega : Ω) :
    (∑ k ∈ Finset.range K,
        (survivalEvent run X k).indicator
          (fun omega' ↦ ‖run.baseStep k omega'‖ ^ 2) omega) ≤
      initialStepBound h params + errorStepConstant h params *
        ∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator
            (fun omega' ↦ ‖run.gradientError k omega'‖ ^ 2) omega := by
  let activePrefixLength : Ω → ℕ := fun omega' ↦
    min K ((exitTime run X omega').untopD K)
  have hKOne : 1 ≤ K := by omega
  -- Hitting-time minimality characterizes exactly the indices in the active prefix.
  have hprefixSpec (omega' : Ω) :
      1 ≤ activePrefixLength omega' ∧
        activePrefixLength omega' ≤ K ∧
        ∀ k < K,
          (k < activePrefixLength omega' ↔
            omega' ∈ survivalEvent run X k) := by
    have hexitLower : (1 : ℕ∞) ≤ exitTime run X omega' := by
      rw [exitTime_def]
      exact MeasureTheory.le_hittingAfter
        (u := run.point) (s := Xᶜ) (n := 1) omega'
    have hdefaultLower : 1 ≤ (exitTime run X omega').untopD K := by
      refine (WithTop.le_untopD_iff
        (fun (_ : (exitTime run X omega' : WithTop ℕ) = ⊤) ↦ hKOne)).2 ?_
      exact hexitLower
    refine ⟨(Nat.le_min).2 ⟨hKOne, hdefaultLower⟩, min_le_left _ _, ?_⟩
    intro k hk
    have hdefault :
        k < (exitTime run X omega').untopD K ↔
          (k : ℕ∞) < exitTime run X omega' := by
      apply WithTop.lt_untopD_iff
      intro hexitTop
      simpa only [hexitTop, WithTop.untopD_top] using hk
    have hsurvival :
        omega' ∈ survivalEvent run X k ↔
          (k : ℕ∞) < exitTime run X omega' :=
      mem_survivalEvent_iff_lt_exitTime run X k omega'
    dsimp only [activePrefixLength]
    rw [lt_min_iff, hdefault, hsurvival]
    simp only [hk, true_and]
  -- One parameterized normalizer handles both survival-indicator sums.
  have hprefixSum (omega' : Ω) (g : ℕ → Ω → ℝ) :
      (∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator (g k) omega') =
        ∑ k ∈ Finset.range (activePrefixLength omega'), g k omega' := by
    have hindicator :
        (∑ k ∈ Finset.range K,
            (survivalEvent run X k).indicator (g k) omega') =
          ∑ k ∈ Finset.range K,
            if k < activePrefixLength omega' then g k omega' else 0 := by
      apply Finset.sum_congr rfl
      intro k hkRange
      have hk : k < K := Finset.mem_range.mp hkRange
      have hactive := (hprefixSpec omega').2.2 k hk
      by_cases hkPrefix : k < activePrefixLength omega'
      · rw [Set.indicator_of_mem (hactive.mp hkPrefix), ite_eq_left hkPrefix]
      · rw [Set.indicator_of_notMem
          (fun hmem ↦ hkPrefix (hactive.mpr hmem)), ite_eq_right hkPrefix]
    rw [hindicator]
    have hsubset :
        Finset.range (activePrefixLength omega') ⊆ Finset.range K :=
      Finset.range_mono (hprefixSpec omega').2.1
    have htrimmed :
        (∑ k ∈ Finset.range (activePrefixLength omega'),
            if k < activePrefixLength omega' then g k omega' else 0) =
          ∑ k ∈ Finset.range K,
            if k < activePrefixLength omega' then g k omega' else 0 :=
      Finset.sum_subset hsubset
        (fun k _hkRange hkPrefix ↦ by
          have hkNotLt : ¬k < activePrefixLength omega' := by
            simpa only [Finset.mem_range] using hkPrefix
          simp only [ite_eq_right hkNotLt])
    calc
      (∑ k ∈ Finset.range K,
          if k < activePrefixLength omega' then g k omega' else 0) =
          ∑ k ∈ Finset.range (activePrefixLength omega'),
            if k < activePrefixLength omega' then g k omega' else 0 :=
        htrimmed.symm
      _ = ∑ k ∈ Finset.range (activePrefixLength omega'), g k omega' := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [ite_eq_left (Finset.mem_range.mp hk)]
  rw [hprefixSum omega (fun k omega' ↦ ‖run.baseStep k omega'‖ ^ 2),
    hprefixSum omega (fun k omega' ↦ ‖run.gradientError k omega'‖ ^ 2)]
  -- Survival through the last active index supplies the fixed-path invariant.
  have hprefix := hprefixSpec omega
  have hlastLt : activePrefixLength omega - 1 < activePrefixLength omega := by
    omega
  have hlastLtK : activePrefixLength omega - 1 < K := by omega
  have hsurvival :
      omega ∈ survivalEvent run X (activePrefixLength omega - 1) :=
    (hprefix.2.2 _ hlastLtK).mp hlastLt
  have hrawBounds := preExitPrefixBounds run X initial_mem h_region omega
    (activePrefixLength omega - 1) hsurvival
  have hendpoint : activePrefixLength omega - 1 + 1 = activePrefixLength omega :=
    Nat.sub_add_cancel hprefix.1
  have hbounds :
      run.BoundedAdmissiblePath (activePrefixLength omega) omega := by
    constructor
    · intro j hj
      have hjRaw : j < activePrefixLength omega - 1 + 1 := by
        simpa only [hendpoint] using hj
      exact hrawBounds.1 j hjRaw
    · intro j hj
      have hjRaw : j < activePrefixLength omega - 1 + 1 := by
        simpa only [hendpoint] using hj
      exact hrawBounds.2.1 j hjRaw
    · intro j hj
      have hjRaw : j ≤ activePrefixLength omega - 1 + 1 := by
        simpa only [hendpoint] using hj
      exact hrawBounds.2.2 j hjRaw
  exact hbounds.sumBaseStepSq_le hprefix.1

/-- For a measurable localization set containing the initial point and satisfying
the region condition, the stopped corrected base-step energy at a horizon of at
least two is bounded by the initial step allowance plus the error step constant
times the stopped corrected gradient-estimation error energy. -/
theorem stoppedBaseStepEnergy_le
    (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X) :
    stoppedBaseStepEnergy run X K ≤
      initialStepBound h params +
        errorStepConstant h params * stoppedGradientErrorEnergy run X K := by
  -- Each survival indicator is integrable by the stopped-process owner API.
  have hstepTerm (k : ℕ) : Integrable
      ((survivalEvent run X k).indicator
        (fun omega ↦ ‖run.baseStep k omega‖ ^ 2)) P := by
    have hrestricted :=
      integrableOn_baseStepSquare_preExit run X hX initial_mem h_region k
    exact hrestricted.integrable_indicator₀
      (nullMeasurableSet_survivalEvent run X hX k)
  have herrorTerm (k : ℕ) : Integrable
      ((survivalEvent run X k).indicator
        (fun omega ↦ ‖run.gradientError k omega‖ ^ 2)) P := by
    have hrestricted :=
      integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k
    exact hrestricted.integrable_indicator₀
      (nullMeasurableSet_survivalEvent run X hX k)
  have hstepIntegrable : Integrable
      (fun omega ↦ ∑ k ∈ Finset.range K,
        (survivalEvent run X k).indicator
          (fun omega' ↦ ‖run.baseStep k omega'‖ ^ 2) omega) P :=
    integrable_finsetSum (Finset.range K) fun k _hk ↦ hstepTerm k
  have herrorIntegrable : Integrable
      (fun omega ↦ ∑ k ∈ Finset.range K,
        (survivalEvent run X k).indicator
          (fun omega' ↦ ‖run.gradientError k omega'‖ ^ 2) omega) P :=
    integrable_finsetSum (Finset.range K) fun k _hk ↦ herrorTerm k
  -- Exchange each finite sum with its integral and recover the stopped energies.
  have hstepIntegral :
      (∫ omega, ∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator
            (fun omega' ↦ ‖run.baseStep k omega'‖ ^ 2) omega ∂P) =
        stoppedBaseStepEnergy run X K := by
    rw [stoppedBaseStepEnergy_def,
      integral_finsetSum (Finset.range K) (fun k _hk ↦ hstepTerm k)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_indicator₀ (nullMeasurableSet_survivalEvent run X hX k)]
  have herrorIntegral :
      (∫ omega, ∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator
            (fun omega' ↦ ‖run.gradientError k omega'‖ ^ 2) omega ∂P) =
        stoppedGradientErrorEnergy run X K := by
    rw [stoppedGradientErrorEnergy_def,
      integral_finsetSum (Finset.range K) (fun k _hk ↦ herrorTerm k)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_indicator₀ (nullMeasurableSet_survivalEvent run X hX k)]
  have hrhsIntegrable : Integrable
      (fun omega ↦ initialStepBound h params + errorStepConstant h params *
        ∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator
            (fun omega' ↦ ‖run.gradientError k omega'‖ ^ 2) omega) P :=
    (integrable_const _).add
      (herrorIntegrable.const_mul (errorStepConstant h params))
  -- Integrate the pathwise telescope and identify both stopped finite sums.
  calc
    stoppedBaseStepEnergy run X K =
        ∫ omega, ∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator
            (fun omega' ↦ ‖run.baseStep k omega'‖ ^ 2) omega ∂P :=
      hstepIntegral.symm
    _ ≤ ∫ omega, (initialStepBound h params + errorStepConstant h params *
        ∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator
            (fun omega' ↦ ‖run.gradientError k omega'‖ ^ 2) omega) ∂P :=
      integral_mono hstepIntegrable hrhsIntegrable
        (activeBaseStepEnergy_le K hK X initial_mem run h_region)
    _ = initialStepBound h params +
        errorStepConstant h params * stoppedGradientErrorEnergy run X K := by
      rw [integral_add (integrable_const _)
          (herrorIntegrable.const_mul (errorStepConstant h params)),
        integral_const_mul, integral_const, Measure.real, measure_univ,
        ENNReal.toReal_one, one_smul, herrorIntegral]

end LALM.Correction.StochasticRun.Localization

end
