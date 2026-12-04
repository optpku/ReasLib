/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/

module

/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedEstimatorRecursion
import ReasLib.Optimization.Algorithms.SPIDER.BatchMoments
import ReasLib.Probability.Independence.IntegralBound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# SPIDER estimator moments for finite stopped attempts

The squared raw gradient error vanishes on inactive states. Independence of
the pre-batch state and its fresh sample row lets statewise moment bounds
control its mean square. At a refresh the bound is the oracle variance
divided by the refresh batch size. At a recursive update the mean square is
bounded by the preceding error moment plus the preceding displacement moment
times the squared mean-square Lipschitz constant divided by the update batch
size.

These refresh and update bounds give integrability throughout a stopped
prefix and supply the estimator recursion used in the energy estimates.
-/

public section

open MeasureTheory
open scoped BigOperators NNReal

namespace LALM.FiniteStopped.StoppedAttemptAnalysis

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
variable {params : LALM.Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- Averaging a positive-size batch after subtracting a fixed vector equals the
batch average minus that vector. -/
private theorem batchAverage_sub
    (batch : ℕ+) (value : ℕ → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) :
    (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, (value i - a) =
      (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, value i - a := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
  have hbatch : (batch : ℝ) ≠ 0 := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, inv_mul_cancel₀ hbatch, one_smul]

/-- The squared raw SPIDER error on a finite pre-batch state and a fresh sample row,
computed against the measurable gradient extension. It is zero unless the activity flag is one. -/
noncomputable def finiteRawGradientErrorObservable
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) : ℝ :=
  if z.1.1 = 1 then
    ‖rawEstimateAt oracle Q B b k z.1.2.1 z.1.2.2.1 z.1.2.2.2.2 z.2 -
      h.objectiveGradientExtension z.1.2.1‖ ^ 2
  else 0

/-- The finite state/batch raw-error observable is
measurable before it is integrated against the stopped attempt law. -/
theorem measurable_finiteRawGradientErrorObservable
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ) :
    Measurable (finiteRawGradientErrorObservable (m := m) h oracle Q B b k) := by
  have hflag : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦ z.1.1) := by
    fun_prop
  have hpoint : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦ z.1.2.1) := by
    fun_prop
  have hraw : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      rawEstimateAt oracle Q B b k z.1.2.1 z.1.2.2.1 z.1.2.2.2.2 z.2) :=
    measurable_rawEstimateAt oracle Q B b k
  unfold finiteRawGradientErrorObservable
  apply Measurable.ite
  · exact measurableSet_eq_fun hflag measurable_const
  · exact ((hraw.sub (h.measurable_objectiveGradientExtension.comp hpoint)).norm.pow_const 2)
  · exact measurable_const

/-- For an in-horizon stopped state and its independent fresh row, assume that the
raw-error sections are integrable under the row law for almost every state and that
their integrals are bounded almost everywhere under the state law by an integrable
majorant. The stopped raw error is then integrable and its mean square is at most the
integral of the majorant under the state law. -/
theorem activeRawGradientErrorMeanSquare_le_of_statewiseBounds
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K)
    (C : PreBatchState n m → ℝ)
    (hsection : ∀ᵐ s ∂P.map (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩),
      Integrable (fun batch ↦ finiteRawGradientErrorObservable h oracle Q B b k
        (s, batch)) (P.map (attempt.batch k)))
    (hC : Integrable C
      (P.map (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)))
    (hbound : ∀ᵐ s ∂P.map (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩),
      (∫ batch, finiteRawGradientErrorObservable h oracle Q B b k
        (s, batch) ∂P.map (attempt.batch k)) ≤ C s) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P ∧
      activeRawGradientErrorMeanSquare attempt k ≤
        ∫ s, C s ∂P.map (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩) := by
  have hstate : AEMeasurable
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩) P :=
    (attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩).aemeasurable
  have hbatch : AEMeasurable (attempt.batch k) P :=
    (attempt.measurable_batch k).aemeasurable
  have hindependent : ProbabilityTheory.IndepFun
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩) (attempt.batch k) P := by
    have hbatch_eq : attempt.batch k = (fun omega i ↦ attempt.sample k i omega) := by
      funext omega i
      rfl
    rw [hbatch_eq]
    simpa only [Fin.castSucc_mk] using
      attempt.independent_state_sample ⟨k, hk⟩
  have hnonnegative : ∀ z : PreBatchState n m × (ℕ → Ξ),
      0 ≤ finiteRawGradientErrorObservable h oracle Q B b k z := by
    intro z
    unfold finiteRawGradientErrorObservable
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hpair :=
    ProbabilityTheory.IndepFun.integrable_comp_pair_and_integral_le
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩) (attempt.batch k)
      (finiteRawGradientErrorObservable h oracle Q B b k) C hindependent hstate hbatch
      (measurable_finiteRawGradientErrorObservable h oracle Q B b k).aemeasurable
      hnonnegative hsection hC hbound
  have hidentify : (fun omega ↦
      finiteRawGradientErrorObservable h oracle Q B b k
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega, attempt.batch k omega)) =ᵐ[P]
      activeRawGradientErrorIntegrand attempt k := by
    exact Filter.Eventually.of_forall fun omega ↦ by
      by_cases hactive : attempt.activeAt ⟨k, Nat.lt_succ_of_lt hk⟩ omega
      · have hflag : (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega).1 = 1 := hactive
        simp only [finiteRawGradientErrorObservable, activeRawGradientErrorIntegrand,
          dif_pos hk, if_pos hflag, if_pos hactive, StoppedAttempt.point]
      · have hflag : (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega).1 ≠ 1 := hactive
        simp only [finiteRawGradientErrorObservable, activeRawGradientErrorIntegrand,
          dif_pos hk, if_neg hflag, if_neg hactive]
  refine ⟨hpair.1.congr hidentify, ?_⟩
  rw [activeRawGradientErrorMeanSquare, ← integral_congr_ae hidentify]
  exact hpair.2

/-- At every in-horizon refresh index, including zero, the active raw squared
error is integrable and its mean is bounded by the oracle noise variance divided
by the refresh batch size. -/
theorem activeRawGradientError_refresh
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K) (hrefresh : k % Q = 0) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P ∧
      activeRawGradientErrorMeanSquare attempt k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
  classical
  let kfin : Fin (K + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  have hstate : AEMeasurable (attempt.state kfin) P :=
    (attempt.measurable_state kfin).aemeasurable
  have hbatch : AEMeasurable (attempt.batch k) P :=
    (attempt.measurable_batch k).aemeasurable
  have hbatchIndependent : ProbabilityTheory.iIndepFun (attempt.sample k) P := by
    have hinjective : Function.Injective (fun i : ℕ ↦ (k, i)) := by
      intro i j hij
      exact congrArg Prod.snd hij
    simpa only using attempt.independent_sample.precomp hinjective
  have hpredicate : MeasurableSet {s : PreBatchState n m |
      s.1 = 1 → s.2.1 ∈ h.region} := by
    have hset : {s : PreBatchState n m | s.1 = 1 → s.2.1 ∈ h.region} =
        {s : PreBatchState n m | s.1 ≠ 1} ∪
          {s : PreBatchState n m | s.2.1 ∈ h.region} := by
      ext s
      by_cases hs : s.1 = 1 <;> simp [hs]
    rw [hset]
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
      (h.isOpen_region.measurableSet.preimage (by fun_prop))
  have hvalid : ∀ᵐ s ∂P.map (attempt.state kfin),
      s.1 = 1 → s.2.1 ∈ h.region := by
    apply (ae_map_iff hstate hpredicate).2
    exact Filter.Eventually.of_forall fun omega hactive ↦ by
      have hactive' : attempt.activeAt kfin omega := by
        simpa only [StoppedAttempt.activeAt, kfin] using hactive
      simpa only [StoppedAttempt.point] using
        (point_mem_region_of_active attempt kfin omega hactive')
  have hsection : ∀ᵐ s ∂P.map (attempt.state kfin),
      Integrable (fun batch ↦ finiteRawGradientErrorObservable h oracle Q B b k
        (s, batch)) (P.map (attempt.batch k)) := by
    filter_upwards [hvalid] with s hsvalid
    by_cases hs : s.1 = 1
    · have hx : s.2.1 ∈ h.region := hsvalid hs
      have hfixed :=
        SPIDER.refreshBatchMeanSquare_le
          (oracle := oracle) s.2.1 hx (attempt.sample k) B
          (fun i ↦ attempt.hasLaw_sample k i) hbatchIndependent
      have hsectionMeasurable : Measurable (fun batch ↦
          finiteRawGradientErrorObservable h oracle Q B b k (s, batch)) :=
        (measurable_finiteRawGradientErrorObservable h oracle Q B b k).comp
          (measurable_const.prodMk measurable_id)
      have hobs (batch : ℕ → Ξ) :
          finiteRawGradientErrorObservable h oracle Q B b k (s, batch) =
            ‖(B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
                (oracle.sampleGradient s.2.1 (batch i) - gradient f s.2.1)‖ ^ 2 := by
        rw [finiteRawGradientErrorObservable, if_pos hs,
          rawEstimateAt_of_refresh oracle Q B b k s.2.1 s.2.2.1 s.2.2.2.2
            batch hrefresh, h.objectiveGradientExtension_eq hx]
        rw [← batchAverage_sub]
      refine (integrable_map_measure hsectionMeasurable.aestronglyMeasurable hbatch).2 ?_
      exact hfixed.1.congr (Filter.Eventually.of_forall fun omega ↦ by
        simpa only [Function.comp_apply, StoppedAttempt.batch] using
          (hobs (attempt.batch k omega)).symm)
    · simpa only [finiteRawGradientErrorObservable, if_neg hs] using
        (integrable_const (μ := P.map (attempt.batch k)) (0 : ℝ))
  have hbound : ∀ᵐ s ∂P.map (attempt.state kfin),
      (∫ batch, finiteRawGradientErrorObservable h oracle Q B b k
        (s, batch) ∂P.map (attempt.batch k)) ≤
          (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
    filter_upwards [hvalid] with s hsvalid
    by_cases hs : s.1 = 1
    · have hx : s.2.1 ∈ h.region := hsvalid hs
      have hfixed :=
        SPIDER.refreshBatchMeanSquare_le
          (oracle := oracle) s.2.1 hx (attempt.sample k) B
          (fun i ↦ attempt.hasLaw_sample k i) hbatchIndependent
      have hsectionMeasurable : Measurable (fun batch ↦
          finiteRawGradientErrorObservable h oracle Q B b k (s, batch)) :=
        (measurable_finiteRawGradientErrorObservable h oracle Q B b k).comp
          (measurable_const.prodMk measurable_id)
      have hobs (batch : ℕ → Ξ) :
          finiteRawGradientErrorObservable h oracle Q B b k (s, batch) =
            ‖(B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
                (oracle.sampleGradient s.2.1 (batch i) - gradient f s.2.1)‖ ^ 2 := by
        rw [finiteRawGradientErrorObservable, if_pos hs,
          rawEstimateAt_of_refresh oracle Q B b k s.2.1 s.2.2.1 s.2.2.2.2
            batch hrefresh, h.objectiveGradientExtension_eq hx]
        rw [← batchAverage_sub]
      rw [integral_map hbatch hsectionMeasurable.aestronglyMeasurable]
      rw [integral_congr_ae (Filter.Eventually.of_forall fun omega ↦ by
        simpa only [Function.comp_apply, StoppedAttempt.batch] using
          hobs (attempt.batch k omega))]
      exact hfixed.2
    · simp only [finiteRawGradientErrorObservable, if_neg hs, integral_zero]
      positivity
  have hbridge := activeRawGradientErrorMeanSquare_le_of_statewiseBounds
    attempt k hk (fun _ ↦ (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ))
      hsection (integrable_const _) hbound
  refine ⟨hbridge.1, hbridge.2.trans_eq ?_⟩
  rw [integral_const, Measure.real,
    Measure.map_apply_of_aemeasurable hstate MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, ENNReal.toReal_one, one_smul]

/-- The measurable statewise majorant used by a
nonrefresh SPIDER update. Its gradient term uses the globally measurable
extension and agrees with `gradient f` on the regularity region. -/
noncomputable def finiteUpdateConditionalBound
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (b : ℕ+) : PreBatchState n m → ℝ := fun s ↦
  if s.1 = 1 then
    ‖s.2.2.2.2 - h.objectiveGradientExtension s.2.2.1‖ ^ 2 +
      (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
        ‖s.2.1 - s.2.2.1‖ ^ 2
  else 0

/-- On an active pre-batch state, the nonrefresh majorant is the preceding squared raw
error against the gradient extension plus the scaled squared displacement. -/
theorem finiteUpdateConditionalBound_of_active
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (b : ℕ+) (s : PreBatchState n m) (hs : s.1 = 1) :
    finiteUpdateConditionalBound h oracle b s =
      ‖s.2.2.2.2 - h.objectiveGradientExtension s.2.2.1‖ ^ 2 +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          ‖s.2.1 - s.2.2.1‖ ^ 2 := by
  simp only [finiteUpdateConditionalBound, if_pos hs]

/-- The statewise nonrefresh majorant vanishes on an
inactive pre-batch state. -/
theorem finiteUpdateConditionalBound_of_inactive
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (b : ℕ+) (s : PreBatchState n m) (hs : s.1 ≠ 1) :
    finiteUpdateConditionalBound h oracle b s = 0 := by
  simp only [finiteUpdateConditionalBound, if_neg hs]

/-- The statewise nonrefresh majorant is measurable. -/
theorem measurable_finiteUpdateConditionalBound
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (b : ℕ+) :
    Measurable (finiteUpdateConditionalBound (m := m) h oracle b) := by
  have hflag : Measurable (fun s : PreBatchState n m ↦ s.1) := by
    fun_prop
  have hcurrent : Measurable (fun s : PreBatchState n m ↦ s.2.1) := by
    fun_prop
  have hprevious : Measurable (fun s : PreBatchState n m ↦ s.2.2.1) := by
    fun_prop
  have hraw : Measurable (fun s : PreBatchState n m ↦ s.2.2.2.2) := by
    fun_prop
  have hgradient : Measurable (fun s : PreBatchState n m ↦
      h.objectiveGradientExtension s.2.2.1) :=
    h.measurable_objectiveGradientExtension.comp hprevious
  have hactive : Measurable (fun s : PreBatchState n m ↦
      ‖s.2.2.2.2 - h.objectiveGradientExtension s.2.2.1‖ ^ 2 +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          ‖s.2.1 - s.2.2.1‖ ^ 2) :=
    ((hraw.sub hgradient).norm.pow_const 2).add
      (((hcurrent.sub hprevious).norm.pow_const 2).const_mul
        ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)))
  unfold finiteUpdateConditionalBound
  apply Measurable.ite
  · exact measurableSet_eq_fun hflag measurable_const
  · exact hactive
  · exact measurable_const

/-- The statewise nonrefresh majorant is nonnegative. -/
theorem finiteUpdateConditionalBound_nonneg
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (b : ℕ+) (s : PreBatchState n m) :
    0 ≤ finiteUpdateConditionalBound h oracle b s := by
  by_cases hs : s.1 = 1
  · rw [finiteUpdateConditionalBound_of_active h oracle b s hs]
    positivity
  · rw [finiteUpdateConditionalBound_of_inactive h oracle b s hs]

/-- On every positive in-horizon transition, the
statewise nonrefresh majorant is bounded by the preceding stopped raw error and
displacement observables. -/
theorem finiteUpdateConditionalBound_state_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K) (hkpos : 0 < k) (omega : Ω) :
    finiteUpdateConditionalBound h oracle b
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega) ≤
      activeRawGradientErrorIntegrand attempt (k - 1) omega +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          activeDisplacementIntegrand attempt (k - 1) omega := by
  let kfin : Fin (K + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  by_cases hactive : attempt.activeAt kfin omega
  · have hj : k - 1 < K := by omega
    let j : Fin K := ⟨k - 1, hj⟩
    have hprev : attempt.activeAt j.castSucc omega := by
      have hprev' := attempt.activeAt_of_le omega (k - 1) k
        (Nat.sub_le k 1) (Nat.le_of_lt hk) hactive
      simpa only [j, Fin.castSucc_mk, kfin] using hprev'
    have hprevNat :
        attempt.activeAt ⟨k - 1, Nat.lt_succ_of_lt hj⟩ omega := by
      simpa only [j, Fin.castSucc_mk] using hprev
    have hsucc : j.succ = kfin := Fin.ext (by dsimp [j, kfin]; omega)
    have hstored := successor_rawEstimate_eq_of_active attempt j omega hprev
    have hpreviousField := successor_previousPoint_eq_of_active attempt j omega hprev
    rw [hsucc] at hstored hpreviousField
    have hflag : (attempt.state kfin omega).1 = 1 := hactive
    rw [finiteUpdateConditionalBound_of_active h oracle b _ hflag,
      activeRawGradientErrorIntegrand, dif_pos hj, if_pos hprevNat,
      activeDisplacementIntegrand, dif_pos hj]
    change _ ≤
      ‖rawEstimateAt oracle Q B b j.1
          (attempt.state j.castSucc omega).2.1
          (attempt.state j.castSucc omega).2.2.1
          (attempt.state j.castSucc omega).2.2.2.2
          (attempt.batch j.1 omega) -
        h.objectiveGradientExtension (attempt.point j.castSucc omega)‖ ^ 2 +
        _ * ‖attempt.point j.succ omega - attempt.point j.castSucc omega‖ ^ 2
    rw [hsucc]
    simp only [StoppedAttempt.point, hpreviousField, hstored, le_refl]
  · have hright :
        0 ≤ activeRawGradientErrorIntegrand attempt (k - 1) omega +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            activeDisplacementIntegrand attempt (k - 1) omega := by
      exact add_nonneg
        (activeRawGradientErrorIntegrand_nonneg attempt (k - 1) omega)
        (mul_nonneg (by positivity)
          (activeDisplacementIntegrand_nonneg attempt (k - 1) omega))
    have hflag :
        (attempt.state kfin omega).1 ≠ 1 := by
      simpa only [StoppedAttempt.activeAt, kfin] using hactive
    rw [finiteUpdateConditionalBound_of_inactive h oracle b _ hflag]
    exact hright

/-- At a positive in-horizon index, a prefix invariant and integrability of the
preceding stopped squared raw error imply integrability of the nonrefresh majorant
composed with the current stopped state. -/
theorem integrable_finiteUpdateConditionalBound_comp
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (k : ℕ) (hk : k < K) (hkpos : 0 < k)
    (hprevious : Integrable
      (activeRawGradientErrorIntegrand attempt (k - 1)) P) :
    Integrable (fun omega ↦ finiteUpdateConditionalBound h oracle b
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega)) P := by
  have hstateMeasurable : Measurable (fun omega ↦
      finiteUpdateConditionalBound h oracle b
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega)) :=
    (measurable_finiteUpdateConditionalBound h oracle b).comp
      (attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩)
  have hdisplacement := integrable_activeDisplacementMeanSquare
    attempt invariant (k - 1)
  have hscaled : Integrable (fun omega ↦
      (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
        activeDisplacementIntegrand attempt (k - 1) omega) P :=
    hdisplacement.const_mul
      ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))
  have hmajorant : Integrable (fun omega ↦
      activeRawGradientErrorIntegrand attempt (k - 1) omega +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          activeDisplacementIntegrand attempt (k - 1) omega) P :=
    hprevious.add hscaled
  refine Integrable.mono_nonneg hmajorant
    hstateMeasurable.aestronglyMeasurable ?_ ?_
  · exact Filter.Eventually.of_forall fun omega ↦
      finiteUpdateConditionalBound_nonneg h oracle b
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega)
  · exact Filter.Eventually.of_forall fun omega ↦
      finiteUpdateConditionalBound_state_le attempt k hk hkpos omega

/-- At a positive in-horizon index, a stopped-prefix invariant and integrability
of the preceding raw squared error bound the integral of the nonrefresh majorant
under the current state law by the preceding raw-error moment plus the scaled
displacement moment. -/
theorem integral_finiteUpdateConditionalBound_map_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (k : ℕ) (hk : k < K) (hkpos : 0 < k)
    (hprevious : Integrable
      (activeRawGradientErrorIntegrand attempt (k - 1)) P) :
    (∫ s, finiteUpdateConditionalBound h oracle b s ∂P.map
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)) ≤
      activeRawGradientErrorMeanSquare attempt (k - 1) +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          activeDisplacementMeanSquare attempt (k - 1) := by
  have hstate : AEMeasurable
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩) P :=
    (attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩).aemeasurable
  have hcomp := integrable_finiteUpdateConditionalBound_comp
    attempt invariant k hk hkpos hprevious
  have hdisplacement := integrable_activeDisplacementMeanSquare
    attempt invariant (k - 1)
  have hscaled : Integrable (fun omega ↦
      (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
        activeDisplacementIntegrand attempt (k - 1) omega) P :=
    hdisplacement.const_mul
      ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))
  have hmajorant : Integrable (fun omega ↦
      activeRawGradientErrorIntegrand attempt (k - 1) omega +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          activeDisplacementIntegrand attempt (k - 1) omega) P :=
    hprevious.add hscaled
  calc
    (∫ s, finiteUpdateConditionalBound h oracle b s ∂P.map
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)) =
        ∫ omega, finiteUpdateConditionalBound h oracle b
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega) ∂P :=
      integral_map hstate
        ((measurable_finiteUpdateConditionalBound h oracle b).aestronglyMeasurable :
          AEStronglyMeasurable (finiteUpdateConditionalBound h oracle b)
            (P.map (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)))
    _ ≤ ∫ omega,
        (activeRawGradientErrorIntegrand attempt (k - 1) omega +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            activeDisplacementIntegrand attempt (k - 1) omega) ∂P :=
      integral_mono hcomp hmajorant fun omega ↦
        finiteUpdateConditionalBound_state_le attempt k hk hkpos omega
    _ = activeRawGradientErrorMeanSquare attempt (k - 1) +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          activeDisplacementMeanSquare attempt (k - 1) := by
      rw [integral_add hprevious hscaled, integral_const_mul,
        activeRawGradientErrorMeanSquare, activeDisplacementMeanSquare]

/-- On an active nonrefresh state, the squared raw error
is the squared norm of the preceding centered error plus the centered same-sample innovation. -/
theorem finiteRawGradientErrorObservable_of_update
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ) (s : PreBatchState n m) (batch : ℕ → Ξ)
    (hs : s.1 = 1) (hx : s.2.1 ∈ h.region)
    (hupdate : k % Q ≠ 0) :
    finiteRawGradientErrorObservable h oracle Q B b k (s, batch) =
      ‖(s.2.2.2.2 - gradient f s.2.2.1) +
        (b : ℝ)⁻¹ • ∑ i ∈ Finset.range b,
          ((oracle.sampleGradient s.2.1 (batch i) -
              oracle.sampleGradient s.2.2.1 (batch i)) -
            (gradient f s.2.1 - gradient f s.2.2.1))‖ ^ 2 := by
  rw [finiteRawGradientErrorObservable, if_pos hs,
    rawEstimateAt_of_not_refresh oracle Q B b k s.2.1 s.2.2.1 s.2.2.2.2
      batch hupdate, h.objectiveGradientExtension_eq hx]
  apply congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
  rw [batchAverage_sub b _ (gradient f s.2.1 - gradient f s.2.2.1)]
  abel

/-- At a fixed active nonrefresh state with both points in the regularity region, the
squared raw error is integrable under the independent row law and its integral is
bounded by the statewise update majorant. -/
theorem finiteRawGradientErrorObservable_updateBatch_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hupdate : k % Q ≠ 0)
    (hbatchIndependent : ProbabilityTheory.iIndepFun (attempt.sample k) P)
    (s : PreBatchState n m) (hs : s.1 = 1)
    (hx : s.2.1 ∈ h.region) (hy : s.2.2.1 ∈ h.region) :
    Integrable (fun batch ↦ finiteRawGradientErrorObservable h oracle Q B b k
        (s, batch)) (P.map (attempt.batch k)) ∧
      (∫ batch, finiteRawGradientErrorObservable h oracle Q B b k
          (s, batch) ∂P.map (attempt.batch k)) ≤
        finiteUpdateConditionalBound h oracle b s := by
  classical
  have hbatch : AEMeasurable (attempt.batch k) P :=
    (attempt.measurable_batch k).aemeasurable
  have hsectionMeasurable : Measurable (fun batch ↦
      finiteRawGradientErrorObservable h oracle Q B b k (s, batch)) :=
    (measurable_finiteRawGradientErrorObservable h oracle Q B b k).comp
      (measurable_const.prodMk measurable_id)
  have hfixed :=
    SPIDER.updateBatchMeanSquare_le
      (oracle := oracle) s.2.1 hx s.2.2.1 hy
        (s.2.2.2.2 - gradient f s.2.2.1) (attempt.sample k) b
        (fun i ↦ attempt.hasLaw_sample k i) hbatchIndependent
  have hobs (batch : ℕ → Ξ) :=
    finiteRawGradientErrorObservable_of_update h oracle Q B b k s batch hs hx hupdate
  have hC : finiteUpdateConditionalBound h oracle b s =
      ‖s.2.2.2.2 - gradient f s.2.2.1‖ ^ 2 +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          ‖s.2.1 - s.2.2.1‖ ^ 2 := by
    rw [finiteUpdateConditionalBound_of_active h oracle b s hs,
      h.objectiveGradientExtension_eq hy]
  constructor
  · refine (integrable_map_measure
      hsectionMeasurable.aestronglyMeasurable hbatch).2 ?_
    exact hfixed.1.congr (Filter.Eventually.of_forall fun omega ↦ by
      simpa only [Function.comp_apply, StoppedAttempt.batch] using
        (hobs (attempt.batch k omega)).symm)
  · rw [hC]
    rw [integral_map hbatch hsectionMeasurable.aestronglyMeasurable]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun omega ↦ by
      simpa only [Function.comp_apply, StoppedAttempt.batch] using
        hobs (attempt.batch k omega))]
    exact hfixed.2

/-- At an in-horizon nonrefresh index, the stopped-prefix invariant and
integrability of the preceding raw squared error imply integrability of the
current active raw squared error. Its mean is bounded by the preceding raw-error
moment plus the preceding displacement moment scaled by the squared oracle
mean-square Lipschitz constant divided by the update batch size. -/
theorem activeRawGradientError_update
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (k : ℕ) (hk : k < K) (hupdate : k % Q ≠ 0)
    (hprevious : Integrable
      (activeRawGradientErrorIntegrand attempt (k - 1)) P) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P ∧
      activeRawGradientErrorMeanSquare attempt k ≤
        activeRawGradientErrorMeanSquare attempt (k - 1) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            activeDisplacementMeanSquare attempt (k - 1) := by
  classical
  have hkpos : 0 < k :=
    Nat.pos_of_ne_zero fun hkZero ↦ hupdate (by simp only [hkZero, Nat.zero_mod])
  let kfin : Fin (K + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  have hstate : AEMeasurable (attempt.state kfin) P :=
    (attempt.measurable_state kfin).aemeasurable
  have hbatchIndependent : ProbabilityTheory.iIndepFun (attempt.sample k) P := by
    have hinjective : Function.Injective (fun i : ℕ ↦ (k, i)) := by
      intro i j hij
      exact congrArg Prod.snd hij
    simpa only using attempt.independent_sample.precomp hinjective
  have hcurrentPredicate : MeasurableSet {s : PreBatchState n m |
      s.1 = 1 → s.2.1 ∈ h.region} := by
    have hset : {s : PreBatchState n m | s.1 = 1 → s.2.1 ∈ h.region} =
        {s : PreBatchState n m | s.1 ≠ 1} ∪
          {s : PreBatchState n m | s.2.1 ∈ h.region} := by
      ext s
      by_cases hs : s.1 = 1 <;> simp [hs]
    rw [hset]
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
      (h.isOpen_region.measurableSet.preimage (by fun_prop))
  have hpreviousPredicate : MeasurableSet {s : PreBatchState n m |
      s.1 = 1 → s.2.2.1 ∈ h.region} := by
    have hset : {s : PreBatchState n m | s.1 = 1 → s.2.2.1 ∈ h.region} =
        {s : PreBatchState n m | s.1 ≠ 1} ∪
          {s : PreBatchState n m | s.2.2.1 ∈ h.region} := by
      ext s
      by_cases hs : s.1 = 1 <;> simp [hs]
    rw [hset]
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
      (h.isOpen_region.measurableSet.preimage (by fun_prop))
  have hvalidCurrent : ∀ᵐ s ∂P.map (attempt.state kfin),
      s.1 = 1 → s.2.1 ∈ h.region := by
    apply (ae_map_iff hstate hcurrentPredicate).2
    exact Filter.Eventually.of_forall fun omega hactiveFlag ↦ by
      have hactive : attempt.activeAt kfin omega := by
        simpa only [StoppedAttempt.activeAt, kfin] using hactiveFlag
      simpa only [StoppedAttempt.point] using
        (point_mem_region_of_active attempt kfin omega hactive)
  have hvalidPrevious : ∀ᵐ s ∂P.map (attempt.state kfin),
      s.1 = 1 → s.2.2.1 ∈ h.region := by
    apply (ae_map_iff hstate hpreviousPredicate).2
    exact Filter.Eventually.of_forall fun omega hactiveFlag ↦ by
      have hactive : attempt.activeAt kfin omega := by
        simpa only [StoppedAttempt.activeAt, kfin] using hactiveFlag
      let j : Fin K := ⟨k - 1, by omega⟩
      have hprev : attempt.activeAt j.castSucc omega := by
        have hprev' := attempt.activeAt_of_le omega (k - 1) k
          (Nat.sub_le k 1) (Nat.le_of_lt hk) hactive
        simpa only [j, Fin.castSucc_mk, kfin] using hprev'
      have hsucc : j.succ = kfin := by
        apply Fin.ext
        dsimp [j, kfin]
        omega
      have hpreviousField :
          (attempt.state kfin omega).2.2.1 =
            (attempt.state j.castSucc omega).2.1 := by
        simpa only [hsucc] using
          (successor_previousPoint_eq_of_active attempt j omega hprev)
      rw [hpreviousField]
      simpa only [StoppedAttempt.point] using
        (point_mem_region_of_active attempt j.castSucc omega hprev)
  have hsection : ∀ᵐ s ∂P.map (attempt.state kfin),
      Integrable (fun batch ↦ finiteRawGradientErrorObservable h oracle Q B b k
        (s, batch)) (P.map (attempt.batch k)) := by
    filter_upwards [hvalidCurrent, hvalidPrevious] with s hsCurrent hsPrevious
    by_cases hs : s.1 = 1
    · exact (finiteRawGradientErrorObservable_updateBatch_le
        attempt k hupdate hbatchIndependent s hs (hsCurrent hs) (hsPrevious hs)).1
    · simpa only [finiteRawGradientErrorObservable, if_neg hs] using
        (integrable_const (μ := P.map (attempt.batch k)) (0 : ℝ))
  have hbound : ∀ᵐ s ∂P.map (attempt.state kfin),
      (∫ batch, finiteRawGradientErrorObservable h oracle Q B b k
          (s, batch) ∂P.map (attempt.batch k)) ≤
        finiteUpdateConditionalBound h oracle b s := by
    filter_upwards [hvalidCurrent, hvalidPrevious] with s hsCurrent hsPrevious
    by_cases hs : s.1 = 1
    · exact (finiteRawGradientErrorObservable_updateBatch_le
        attempt k hupdate hbatchIndependent s hs (hsCurrent hs) (hsPrevious hs)).2
    · rw [finiteUpdateConditionalBound_of_inactive h oracle b s hs]
      simp only [finiteRawGradientErrorObservable, if_neg hs, integral_zero]
      exact le_rfl
  have hCcomp := integrable_finiteUpdateConditionalBound_comp
    attempt invariant k hk hkpos hprevious
  have hCmap : Integrable (finiteUpdateConditionalBound h oracle b)
      (P.map (attempt.state kfin)) :=
    (integrable_map_measure
      (measurable_finiteUpdateConditionalBound h oracle b).aestronglyMeasurable
      hstate).2 hCcomp
  have hbridge := activeRawGradientErrorMeanSquare_le_of_statewiseBounds
    attempt k hk (finiteUpdateConditionalBound h oracle b) hsection hCmap hbound
  exact ⟨hbridge.1, hbridge.2.trans
    (integral_finiteUpdateConditionalBound_map_le
      attempt invariant k hk hkpos hprevious)⟩

/-- The oracle assumptions and a stopped-prefix invariant imply
the full finite SPIDER moment recursion for the actual stopped observables. -/
theorem FiniteStoppedSPIDERRecursion.ofPrefixInvariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt) :
    FiniteStoppedSPIDERRecursion attempt := by
  have hraw : ∀ k, k < K →
      Integrable (activeRawGradientErrorIntegrand attempt k) P := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        by_cases hrefresh : k % Q = 0
        · exact (activeRawGradientError_refresh attempt k hk hrefresh).1
        · have hkpos : 0 < k :=
            Nat.pos_of_ne_zero fun hkZero ↦
              hrefresh (by simp only [hkZero, Nat.zero_mod])
          have hprevious : Integrable
              (activeRawGradientErrorIntegrand attempt (k - 1)) P :=
            ih (k - 1) (by omega) (by omega)
          exact (activeRawGradientError_update
            attempt invariant k hk hrefresh hprevious).1
  refine
    { raw_integrable := hraw
      refresh_bound := ?_
      update_bound := ?_ }
  · intro k hk hrefresh
    exact (activeRawGradientError_refresh attempt k hk hrefresh).2
  · intro k hk hkpos hupdate
    have hprevious : Integrable
        (activeRawGradientErrorIntegrand attempt (k - 1)) P :=
      hraw (k - 1) (by omega)
    exact (activeRawGradientError_update
      attempt invariant k hk hupdate hprevious).2

/-- A stopped-prefix invariant yields the finite stopped energy coupling for the same
attempt by supplying the path invariant and deriving the SPIDER moment recursion. -/
theorem FiniteStoppedEnergyCoupling.ofPrefixInvariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt) :
    FiniteStoppedEnergyCoupling attempt where
  pathInvariant := invariant
  spiderRecursion := FiniteStoppedSPIDERRecursion.ofPrefixInvariant attempt invariant

end LALM.FiniteStopped.StoppedAttemptAnalysis

end
