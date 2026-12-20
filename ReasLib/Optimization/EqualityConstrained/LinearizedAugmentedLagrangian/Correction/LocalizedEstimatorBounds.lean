/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.LocalizedObservables
import ReasLib.Data.Finset.BlockPrefixes
import ReasLib.Optimization.Algorithms.SPIDER.BatchMoments
import ReasLib.Probability.Independence.IntegralBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized SPIDER estimator bounds for corrected runs

Independence of the localized pre-batch state and fresh samples lifts
statewise SPIDER moment bounds to expected squared errors restricted to
surviving paths. A refresh contributes the oracle variance divided by
the refresh batch size. Between refreshes the bound accumulates the
expected squared corrected displacements, weighted by the squared
mean-square Lipschitz constant divided by the update batch size.

Radial clipping can only reduce the error. Summing over the horizon
bounds the stopped gradient-error energy by a refresh term and a
multiple of the stopped base-step energy.
-/

public section

open MeasureTheory
open scoped BigOperators NNReal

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
variable {params : Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+} {confidence : ℝ}

/-- For a localized run, statewise bounds on the fresh-batch integrals transfer through
adapted-state independence to the survival-masked raw gradient error. If every section
is integrable and its integral is bounded by an envelope integrable under the state
law, the masked squared error is integrable and its mean square is bounded by the
integral of the envelope under that law. -/
theorem activeRawGradientErrorMeanSquare_le_of_sectionBounds
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ) (C : LocalizedPreBatchState h params X → ℝ)
    (hsection : ∀ s, Integrable (fun batch ↦
      localizedRawGradientErrorObservable h oracle params Q B b X k
        (s, batch)) (P.map fun omega i ↦ run.sample k i omega))
    (hC : Integrable C
      (P.map (localizedPreBatchState run X initial_mem h_region k)))
    (hbound : ∀ s,
      (∫ batch, localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch) ∂P.map fun omega i ↦ run.sample k i omega) ≤ C s) :
    Integrable (activeRawGradientErrorIntegrand run X k) P ∧
      activeRawGradientErrorMeanSquare run X k ≤
        ∫ s, C s ∂P.map (localizedPreBatchState run X initial_mem h_region k) := by
  have hstate := aemeasurable_localizedPreBatchState
    run X hX initial_mem h_region k
  have hfreshBatch : AEMeasurable (fun omega i ↦ run.sample k i omega) P :=
    AEMeasurable.of_eval fun i ↦ (run.hasLaw_sample k i).aemeasurable
  have hindependent := indepFun_localizedPreBatchState_freshBatch
    run X hX initial_mem h_region k
  have hnonnegative : ∀ z :
      LocalizedPreBatchState h params X × (ℕ → Ξ),
      0 ≤ localizedRawGradientErrorObservable h oracle params Q B b X k z := by
    rintro ⟨s, batch⟩
    cases s with
    | inl inactive =>
        rw [localizedRawGradientErrorObservable_apply]
    | inr active =>
        rw [localizedRawGradientErrorObservable_apply]
        positivity
  have hpair := ProbabilityTheory.IndepFun.integrable_comp_pair_and_integral_le
    (localizedPreBatchState run X initial_mem h_region k)
    (fun omega i ↦ run.sample k i omega)
    (localizedRawGradientErrorObservable h oracle params Q B b X k) C
    hindependent hstate hfreshBatch
    (measurable_localizedRawGradientErrorObservable
      h oracle params Q B b X k).aemeasurable
    hnonnegative (Filter.Eventually.of_forall hsection) hC
    (Filter.Eventually.of_forall hbound)
  have hidentify : (fun omega ↦
      localizedRawGradientErrorObservable h oracle params Q B b X k
        (localizedPreBatchState run X initial_mem h_region k omega,
          fun i ↦ run.sample k i omega)) =ᵐ[P]
      activeRawGradientErrorIntegrand run X k :=
    Filter.Eventually.of_forall fun omega ↦
      localizedRawGradientErrorObservable_apply_run
        run X initial_mem h_region k omega
  -- Identify the independent pair with the actual masked run observable.
  refine ⟨hpair.1.congr hidentify, ?_⟩
  rw [activeRawGradientErrorMeanSquare_def,
    ← integral_congr_ae hidentify]
  exact hpair.2

/-- At a refresh index of a localized run, the survival-masked squared raw gradient
error is integrable and its mean square is bounded by the oracle noise variance
divided by the refresh batch size. -/
theorem activeRawGradientErrorMeanSquare_le_of_refresh
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ) (hrefresh : k % Q = 0) :
    Integrable (activeRawGradientErrorIntegrand run X k) P ∧
      activeRawGradientErrorMeanSquare run X k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
  classical
  have hfreshBatch : AEMeasurable (fun omega i ↦ run.sample k i omega) P :=
    AEMeasurable.of_eval fun i ↦ (run.hasLaw_sample k i).aemeasurable
  have hbatchIndependent : ProbabilityTheory.iIndepFun (run.sample k) P := by
    have hinjective : Function.Injective (fun i : ℕ ↦ (k, i)) := by
      intro i j hij
      exact congrArg Prod.snd hij
    simpa only using run.independent_sample.precomp hinjective
  have hsection : ∀ s : LocalizedPreBatchState h params X,
      Integrable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) (P.map fun omega i ↦ run.sample k i omega) := by
    intro s
    have hsectionMeasurable : Measurable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) :=
      (measurable_localizedRawGradientErrorObservable
        h oracle params Q B b X k).comp
          (measurable_const.prodMk measurable_id)
    cases s with
    | inl inactive =>
        simpa only [localizedRawGradientErrorObservable_apply] using
          (integrable_const (μ :=
            P.map fun omega i ↦ run.sample k i omega) (0 : ℝ))
    | inr active =>
        have hcurrent : active.1.1 ∈ h.region :=
          h_region.thickening_subset
            (Metric.self_subset_cthickening X active.current_mem)
        have hfixed := SPIDER.refreshBatchMeanSquare_le
          (oracle := oracle) active.1.1 hcurrent (run.sample k) B
          (run.hasLaw_sample k) hbatchIndependent
        have hgradient := h.objectiveGradientExtension_eq hcurrent
        refine (integrable_map_measure
          hsectionMeasurable.aestronglyMeasurable hfreshBatch).2 ?_
        simpa only [Function.comp_def,
          localizedRawGradientErrorObservable_of_refresh, hrefresh,
          hgradient] using hfixed.1
  have hbound : ∀ s : LocalizedPreBatchState h params X,
      (∫ batch, localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch) ∂P.map fun omega i ↦ run.sample k i omega) ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
    intro s
    have hsectionMeasurable : Measurable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) :=
      (measurable_localizedRawGradientErrorObservable
        h oracle params Q B b X k).comp
          (measurable_const.prodMk measurable_id)
    cases s with
    | inl inactive =>
        simp only [localizedRawGradientErrorObservable_apply, integral_zero]
        positivity
    | inr active =>
        have hcurrent : active.1.1 ∈ h.region :=
          h_region.thickening_subset
            (Metric.self_subset_cthickening X active.current_mem)
        have hfixed := SPIDER.refreshBatchMeanSquare_le
          (oracle := oracle) active.1.1 hcurrent (run.sample k) B
          (run.hasLaw_sample k) hbatchIndependent
        have hgradient := h.objectiveGradientExtension_eq hcurrent
        rw [integral_map hfreshBatch hsectionMeasurable.aestronglyMeasurable]
        simpa only [Function.comp_apply,
          localizedRawGradientErrorObservable_of_refresh, hrefresh,
          hgradient] using hfixed.2
  have hstate := aemeasurable_localizedPreBatchState
    run X hX initial_mem h_region k
  have hbridge := activeRawGradientErrorMeanSquare_le_of_sectionBounds
    run X hX initial_mem h_region k
    (fun _ ↦ (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ))
    hsection (integrable_const _) hbound
  refine ⟨hbridge.1, hbridge.2.trans_eq ?_⟩
  -- The mapped adapted-state law remains a probability measure.
  rw [integral_const, Measure.real,
    Measure.map_apply_of_aemeasurable hstate MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, ENNReal.toReal_one, one_smul]

/-- At a nonrefresh index of a localized run, integrability of the preceding
survival-masked squared raw gradient error implies integrability at the current index.
The mean square increases by at most the preceding masked displacement mean square
times the squared oracle mean-square Lipschitz constant divided by the update batch size. -/
theorem activeRawGradientErrorMeanSquare_le_of_update
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ) (hupdate : k % Q ≠ 0)
    (hprevious : Integrable
      (activeRawGradientErrorIntegrand run X (k - 1)) P) :
    Integrable (activeRawGradientErrorIntegrand run X k) P ∧
      activeRawGradientErrorMeanSquare run X k ≤
        activeRawGradientErrorMeanSquare run X (k - 1) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            activePointDisplacementMeanSquare run X (k - 1) := by
  classical
  have hk : 0 < k :=
    Nat.pos_of_ne_zero fun hkZero ↦ hupdate (by simp only [hkZero, Nat.zero_mod])
  have hfreshBatch : AEMeasurable (fun omega i ↦ run.sample k i omega) P :=
    AEMeasurable.of_eval fun i ↦ (run.hasLaw_sample k i).aemeasurable
  have hbatchIndependent : ProbabilityTheory.iIndepFun (run.sample k) P := by
    have hinjective : Function.Injective (fun i : ℕ ↦ (k, i)) := by
      intro i j hij
      exact congrArg Prod.snd hij
    simpa only using run.independent_sample.precomp hinjective
  have hsection : ∀ s : LocalizedPreBatchState h params X,
      Integrable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) (P.map fun omega i ↦ run.sample k i omega) := by
    intro s
    have hsectionMeasurable : Measurable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) :=
      (measurable_localizedRawGradientErrorObservable
        h oracle params Q B b X k).comp
          (measurable_const.prodMk measurable_id)
    cases s with
    | inl inactive =>
        simpa only [localizedRawGradientErrorObservable_apply] using
          (integrable_const (μ :=
            P.map fun omega i ↦ run.sample k i omega) (0 : ℝ))
    | inr active =>
        have hcurrent : active.1.1 ∈ h.region :=
          h_region.thickening_subset
            (Metric.self_subset_cthickening X active.current_mem)
        have hfixed := SPIDER.updateBatchMeanSquare_le
          (oracle := oracle) active.1.1 hcurrent active.1.2.1
          active.previous_mem_region
          (active.1.2.2.2 - gradient f active.1.2.1)
          (run.sample k) b (run.hasLaw_sample k) hbatchIndependent
        have hgradient := h.objectiveGradientExtension_eq hcurrent
        refine (integrable_map_measure
          hsectionMeasurable.aestronglyMeasurable hfreshBatch).2 ?_
        refine hfixed.1.congr (Filter.Eventually.of_forall fun omega ↦ ?_)
        rw [Function.comp_apply,
          localizedRawGradientErrorObservable_of_update active
          (fun i ↦ run.sample k i omega) k hupdate, hgradient]
  have hbound : ∀ s : LocalizedPreBatchState h params X,
      (∫ batch, localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch) ∂P.map fun omega i ↦ run.sample k i omega) ≤
        localizedUpdateConditionalBound h oracle params b X s := by
    intro s
    have hsectionMeasurable : Measurable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) :=
      (measurable_localizedRawGradientErrorObservable
        h oracle params Q B b X k).comp
          (measurable_const.prodMk measurable_id)
    cases s with
    | inl inactive =>
        simp only [localizedRawGradientErrorObservable_apply,
          localizedUpdateConditionalBound_apply, integral_zero]
        exact le_rfl
    | inr active =>
        have hcurrent : active.1.1 ∈ h.region :=
          h_region.thickening_subset
            (Metric.self_subset_cthickening X active.current_mem)
        have hfixed := SPIDER.updateBatchMeanSquare_le
          (oracle := oracle) active.1.1 hcurrent active.1.2.1
          active.previous_mem_region
          (active.1.2.2.2 - gradient f active.1.2.1)
          (run.sample k) b (run.hasLaw_sample k) hbatchIndependent
        have hgradient := h.objectiveGradientExtension_eq hcurrent
        rw [integral_map hfreshBatch hsectionMeasurable.aestronglyMeasurable,
          localizedUpdateConditionalBound_apply]
        rw [integral_congr_ae (Filter.Eventually.of_forall fun omega ↦
          localizedRawGradientErrorObservable_of_update active
            (fun i ↦ run.sample k i omega) k hupdate), hgradient]
        exact hfixed.2
  have hC := integrable_localizedUpdateConditionalBound_map
    run X hX initial_mem h_region k hk hprevious
  have hbridge := activeRawGradientErrorMeanSquare_le_of_sectionBounds
    run X hX initial_mem h_region k
    (localizedUpdateConditionalBound h oracle params b X)
    hsection hC hbound
  -- The mapped conditional-bound theorem already owns enlargement to the
  -- predecessor survival event.
  exact ⟨hbridge.1, hbridge.2.trans
    (integral_localizedUpdateConditionalBound_map_le
      run X hX initial_mem h_region k hk hprevious)⟩

/-- At every index of a localized run, the survival-masked squared raw SPIDER error is
integrable. Its mean square is bounded by the refresh variance divided by the refresh
batch size plus the sum of the masked displacement mean squares since the most recent
refresh and before the current index, scaled by the squared oracle mean-square Lipschitz
constant divided by the update batch size. -/
theorem activeRawGradientErrorMeanSquare_le_lastRefresh
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ) :
    Integrable (activeRawGradientErrorIntegrand run X k) P ∧
      activeRawGradientErrorMeanSquare run X k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k,
              activePointDisplacementMeanSquare run X j := by
  classical
  -- Strong induction resets at refresh indices and extends one update at a time.
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hrefresh : k % Q = 0
      · have hone := activeRawGradientErrorMeanSquare_le_of_refresh
          run X hX initial_mem h_region k hrefresh
        refine ⟨hone.1, ?_⟩
        simpa only [hrefresh, Nat.sub_zero, Finset.Ico_self,
          Finset.sum_empty, mul_zero, add_zero] using hone.2
      · have hkPositive : 0 < k :=
          Nat.pos_of_ne_zero fun hkZero ↦
            hrefresh (by simp only [hkZero, Nat.zero_mod])
        have hkPredSucc : k - 1 + 1 = k := by omega
        have hprevious := ih (k - 1) (by omega)
        have hone := activeRawGradientErrorMeanSquare_le_of_update
          run X hX initial_mem h_region k hrefresh hprevious.1
        refine ⟨hone.1, ?_⟩
        have hQGtOne : 1 < (Q : ℕ) := by
          have hQPositive : 0 < (Q : ℕ) := Q.pos
          by_contra hnot
          have hQeq : (Q : ℕ) = 1 := by omega
          exact hrefresh (by rw [hQeq, Nat.mod_one])
        have hmodSucc :
            k % Q = ((k - 1) % Q + 1) % Q := by
          conv_lhs => rw [← hkPredSucc]
          rw [Nat.add_mod, Nat.mod_eq_of_lt hQGtOne]
        have hpreviousRemainderSucc : (k - 1) % Q + 1 < Q := by
          have hpreviousModLt : (k - 1) % Q < Q :=
            Nat.mod_lt (k - 1) Q.pos
          by_contra hnot
          have heq : (k - 1) % Q + 1 = Q := by omega
          apply hrefresh
          rw [hmodSucc, heq, Nat.mod_self]
        have hkModSucc : k % Q = (k - 1) % Q + 1 := by
          rw [hmodSucc, Nat.mod_eq_of_lt hpreviousRemainderSucc]
        have hblockStart :
            k - k % Q = (k - 1) - (k - 1) % Q := by
          omega
        have hstart_le : k - k % Q ≤ k - 1 := by
          have hkModPositive : 0 < k % Q := Nat.pos_of_ne_zero hrefresh
          omega
        have hblockSum :
            (∑ j ∈ Finset.Ico (k - k % Q) k,
                activePointDisplacementMeanSquare run X j) =
              (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                  activePointDisplacementMeanSquare run X j) +
                activePointDisplacementMeanSquare run X (k - 1) := by
          calc
            (∑ j ∈ Finset.Ico (k - k % Q) k,
                activePointDisplacementMeanSquare run X j) =
                ∑ j ∈ Finset.Ico (k - k % Q) ((k - 1) + 1),
                  activePointDisplacementMeanSquare run X j := by
                    rw [hkPredSucc]
            _ = (∑ j ∈ Finset.Ico (k - k % Q) (k - 1),
                  activePointDisplacementMeanSquare run X j) +
                activePointDisplacementMeanSquare run X (k - 1) :=
              Finset.sum_Ico_succ_top hstart_le
                (activePointDisplacementMeanSquare run X)
            _ = (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                  activePointDisplacementMeanSquare run X j) +
                activePointDisplacementMeanSquare run X (k - 1) := by
              rw [hblockStart]
        -- Insert the induction bound, then merge the final displacement into the block sum.
        calc
          activeRawGradientErrorMeanSquare run X k ≤
              activeRawGradientErrorMeanSquare run X (k - 1) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  activePointDisplacementMeanSquare run X (k - 1) := hone.2
          _ ≤ ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                    activePointDisplacementMeanSquare run X j) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                activePointDisplacementMeanSquare run X (k - 1) :=
            add_le_add hprevious.2 le_rfl
          _ = (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico (k - k % Q) k,
                    activePointDisplacementMeanSquare run X j := by
            rw [hblockSum]
            ring

/-- For a measurable localization set containing the initial point and satisfying
the region condition, radial clipping cannot increase the survival-restricted
mean-square gradient error at any index with integrable masked squared raw error. -/
theorem activeGradientErrorMeanSquare_le_raw
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ)
    (hraw : Integrable (activeRawGradientErrorIntegrand run X k) P) :
    (∫ omega in survivalEvent run X k, ‖run.gradientError k omega‖ ^ 2 ∂P) ≤
      activeRawGradientErrorMeanSquare run X k := by
  have hsurvival := nullMeasurableSet_survivalEvent run X hX k
  have hclipped : Integrable
      ((survivalEvent run X k).indicator
        (fun omega ↦ ‖run.gradientError k omega‖ ^ 2)) P :=
    (integrableOn_gradientErrorSquare_preExit
      run X hX initial_mem h_region k).integrable_indicator₀ hsurvival
  -- On survival, region regularity puts the true gradient inside the clipping ball.
  have hpointwise (omega : Ω) :
      (survivalEvent run X k).indicator
          (fun omega' ↦ ‖run.gradientError k omega'‖ ^ 2) omega ≤
        activeRawGradientErrorIntegrand run X k omega := by
    by_cases homega : omega ∈ survivalEvent run X k
    · have hsegment :=
        (preExitPrefixBounds run X initial_mem h_region omega k homega).1 k
          (Nat.lt_succ_self k)
      have hx : run.point k omega ∈ h.region :=
        base_mem_region h (run.point k omega) (run.baseStep k omega) hsegment
      rw [Set.indicator_of_mem homega,
        activeRawGradientErrorIntegrand_of_mem run X k omega homega,
        run.gradientError_apply, run.gradientEstimate_apply, SPIDER.estimate_apply]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (SPIDER.norm_clip_sub_le h.gradientBound _ _
          (h.norm_gradient_le _ hx)) 2
    · rw [Set.indicator_of_notMem homega,
        activeRawGradientErrorIntegrand_of_not_mem run X k omega homega]
  -- Integrate the pointwise clipping contraction in the two canonical spellings.
  rw [← integral_indicator₀ hsurvival, activeRawGradientErrorMeanSquare_def]
  exact integral_mono hclipped hraw hpointwise

/-- For a measurable localization set containing the initial point and satisfying
the region condition, the sum of the active corrected displacement mean squares
over a finite horizon is at most the squared corrected displacement factor times
the stopped base-step energy. -/
theorem sumActivePointDisplacementMeanSquare_le_baseStepEnergy
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    ∑ k ∈ Finset.range K, activePointDisplacementMeanSquare run X k ≤
      displacementFactor h params.delta ^ 2 * stoppedBaseStepEnergy run X K := by
  -- Sum the fixed-index survival bounds before identifying the stopped energy.
  calc
    ∑ k ∈ Finset.range K, activePointDisplacementMeanSquare run X k ≤
        ∑ k ∈ Finset.range K,
          displacementFactor h params.delta ^ 2 *
            ∫ omega in survivalEvent run X k,
              ‖run.baseStep k omega‖ ^ 2 ∂P := by
      exact Finset.sum_le_sum fun k _hk ↦
        activePointDisplacementMeanSquare_le_baseStep
          run X hX initial_mem h_region k
    _ = displacementFactor h params.delta ^ 2 *
        stoppedBaseStepEnergy run X K := by
      rw [stoppedBaseStepEnergy_def, Finset.mul_sum]

/-- For a measurable localization set containing the initial point and satisfying
the region condition, the stopped corrected gradient-error energy is bounded by
the refresh variance per index summed over the horizon plus the stopped base-step
energy scaled by the refresh period, squared oracle mean-square Lipschitz constant,
and squared corrected displacement factor, divided by the update batch size. -/
theorem stoppedGradientErrorEnergy_le_baseStep
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    stoppedGradientErrorEnergy run X K ≤
      (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
        ((Q : ℝ) * (oracle.meanSquareLipschitz : ℝ) ^ 2 *
            displacementFactor h params.delta ^ 2 / (b : ℝ)) *
          stoppedBaseStepEnergy run X K := by
  classical
  -- Route correction: localization supplies only survival-restricted path bounds,
  -- so the global-prefix accumulated estimator theorem is not applicable here.
  -- Compose the latest-refresh raw estimate with clipping at each active index.
  have hactiveBound (k : ℕ) (hk : k < K) :
      (∫ omega in survivalEvent run X k,
          ‖run.gradientError k omega‖ ^ 2 ∂P) ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k,
              activePointDisplacementMeanSquare run X j := by
    have hraw := activeRawGradientErrorMeanSquare_le_lastRefresh
      run X hX initial_mem h_region k
    exact (activeGradientErrorMeanSquare_le_raw
      run X hX initial_mem h_region k hraw.1).trans hraw.2
  have hblockCount := Finset.sum_blockPrefixes_le
    (activePointDisplacementMeanSquare run X)
    (activePointDisplacementMeanSquare_nonneg run X) Q K Q.pos
  have hdisplacement :=
    sumActivePointDisplacementMeanSquare_le_baseStepEnergy
      run X hX initial_mem h_region K
  have hvarianceCoefficient :
      0 ≤ (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) := by
    positivity
  have hblockCoefficient :
      0 ≤ (Q : ℝ) * ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) hvarianceCoefficient
  -- Sum, count each displacement at most once per refresh position, and transport once.
  rw [stoppedGradientErrorEnergy_def]
  calc
    ∑ k ∈ Finset.range K,
        ∫ omega in survivalEvent run X k,
          ‖run.gradientError k omega‖ ^ 2 ∂P ≤
        ∑ k ∈ Finset.range K,
          ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              ∑ j ∈ Finset.Ico (k - k % Q) k,
                activePointDisplacementMeanSquare run X j) := by
      exact Finset.sum_le_sum fun k hk ↦
        hactiveBound k (Finset.mem_range.mp hk)
    _ = (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ k ∈ Finset.range K,
              ∑ j ∈ Finset.Ico (k - k % Q) k,
                activePointDisplacementMeanSquare run X j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.mul_sum]
      ring
    _ ≤ (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ((Q : ℝ) * ∑ k ∈ Finset.range K,
              activePointDisplacementMeanSquare run X k) :=
      add_le_add_right
        (mul_le_mul_of_nonneg_left hblockCount hvarianceCoefficient) _
    _ = (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          ((Q : ℝ) * ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))) *
            ∑ k ∈ Finset.range K,
              activePointDisplacementMeanSquare run X k := by
      ring
    _ ≤ (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          ((Q : ℝ) * ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))) *
            (displacementFactor h params.delta ^ 2 *
              stoppedBaseStepEnergy run X K) :=
      add_le_add_right
        (mul_le_mul_of_nonneg_left hdisplacement hblockCoefficient) _
    _ = (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          ((Q : ℝ) * (oracle.meanSquareLipschitz : ℝ) ^ 2 *
              displacementFactor h params.delta ^ 2 / (b : ℝ)) *
            stoppedBaseStepEnergy run X K := by
      ring

end LALM.Correction.StochasticRun.Localization

end
