/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Probability.PMF.Uniform
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.RestartBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.UniformOutput
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedUniformOutput
public import ReasLib.MeasureTheory.Integral.Prod
public import ReasLib.MeasureTheory.MeasurableSpace.CountableCover
public import ReasLib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Residual bounds for the first successful corrected LALM attempt

Within each attempt, independence of the uniform selector from the trajectory
gives a bound on the squared KKT residual integrated over successful paths.
Independence across attempts lets that bound pass to the first successful
attempt by summing over the disjoint first-acceptance events.

Under the localization hypotheses the returned primal and multiplier are almost
everywhere measurable. Their mean squared residual is at most the stochastic
complexity constant divided by `(1 - confidence) * (K - 1)`, yielding a stochastic
approximate KKT pair at the confidence-adjusted iteration threshold.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

namespace LALM.Correction

open LALM.StochasticRun.UniformOutput

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
namespace SafeguardedRestart

open StochasticRun.Localization

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

open SPIDER.Correction

/-- The complete observable record of one corrected
restart attempt. -/
private abbrev AttemptObservable (Ξ : Type u) (n m : ℕ) :=
  ℕ × ((ℕ → ℕ → Ξ) ×
    (ℕ → EuclideanSpace ℝ (Fin n)) ×
    (ℕ → EuclideanSpace ℝ (Fin m)) ×
    (ℕ → EuclideanSpace ℝ (Fin n)))

/-- The squared residual selected within one fixed
corrected restart attempt. -/
private noncomputable def selectedAttemptResidualSq
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal
    (KKT.residual f c
      ((restart.attempt i).point (restart.outputIndex i omega + 1) omega)
      ((restart.attempt i).multiplier (restart.outputIndex i omega + 1) omega) ^ 2)

/-- The point and multiplier trajectories form the
attempt observable needed by the selected-residual calculation. -/
private def pointMultiplierObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) :
    (ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → EuclideanSpace ℝ (Fin m)) :=
  (fun k ↦ (restart.attempt i).point k omega,
    fun k ↦ (restart.attempt i).multiplier k omega)

/-- Every corrected point-multiplier trajectory
observable is almost-everywhere measurable. -/
private lemma aemeasurablePointMultiplierObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : AEMeasurable (pointMultiplierObservable restart i) ℙ := by
  -- Assemble the two corrected trajectories coordinatewise.
  exact (aemeasurable_pi_iff.2 fun k ↦
    (restart.attempt i).aemeasurable_point k).prodMk
      (aemeasurable_pi_iff.2 fun k ↦
        (restart.attempt i).aemeasurable_multiplier k)

/-- The uniform selector is independent of the point
and multiplier trajectories in its corrected attempt. -/
private lemma outputIndex_indep_pointMultiplierObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : ProbabilityTheory.IndepFun (restart.outputIndex i)
      (pointMultiplierObservable restart i) ℙ := by
  -- Project the needed trajectories from the certified complete attempt record.
  have hprojection : Measurable
      (fun z :
        (ℕ → ℕ → Ξ) ×
          (ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m)) ×
          (ℕ → EuclideanSpace ℝ (Fin n)) ↦
        (z.2.1, z.2.2.1)) :=
    measurable_snd.fst.prodMk measurable_snd.snd.fst
  unfold pointMultiplierObservable
  simpa only [Function.comp_def, id_eq] using
    (restart.outputIndex_indep_attempt i).comp measurable_id hprojection

/-- A corrected attempt selector lies almost surely
in the finite support of its prescribed uniform law. -/
private lemma outputIndex_mem_uniformRange
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    ∀ᵐ omega ∂ℙ, restart.outputIndex i omega ∈ Finset.Icc 1 (K - 1) := by
  let p := StochasticRun.UniformOutput.indexLaw K hK
  let s := Finset.Icc 1 (K - 1)
  have hpSupport : ∀ᵐ k ∂p.toMeasure, k ∈ s := by
    rw [ae_iff_of_countable]
    intro k hkMeasure
    by_contra hk
    have hk' : k ∉ Finset.Icc 1 (K - 1) := by
      simpa only [s] using hk
    have hpZero : p k = 0 := by
      simp only [p, StochasticRun.UniformOutput.indexLaw,
        PMF.uniformOnFinset_apply, ite_eq_right hk']
    have hsingleton : p.toMeasure {k} = p k :=
      PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k)
    exact hkMeasure (hsingleton.trans hpZero)
  have hpSupport' :
      ∀ᵐ k ∂(StochasticRun.UniformOutput.indexLaw K hK).toMeasure,
        k ∈ Finset.Icc 1 (K - 1) := by
    simpa only [p, s] using hpSupport
  exact ((restart.outputIndex_hasLaw i).ae_iff (measurable_of_countable _)).mpr
    hpSupport'

/-- The selected corrected residual restricted to
trajectory completion, expressed on selector-trajectory data. -/
private noncomputable def restrictedTrajectoryResidualSq
    (h : EqualityConstrained.Regularity f c)
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (output : ℕ ×
      ((ℕ → EuclideanSpace ℝ (Fin n)) ×
        (ℕ → EuclideanSpace ℝ (Fin m)))) : ℝ≥0∞ :=
  {output | output.1 ∈ Finset.Icc 1 (K - 1) ∧
      ∀ j ∈ Finset.Icc 1 K, output.2.1 j ∈ X}.indicator
    (fun output ↦ ENNReal.ofReal
      (KKT.residualExtension h
        (output.2.1 (output.1 + 1), output.2.2 (output.1 + 1)) ^ 2)) output

/-- The trajectory-form corrected
success-restricted residual is measurable. -/
private lemma measurableRestrictedTrajectoryResidualSq
    (h : EqualityConstrained.Regularity f c)
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) :
    Measurable (restrictedTrajectoryResidualSq h K X) := by
  -- Completion is a finite intersection of measurable coordinate events.
  have hcoordinate (j : ℕ) : MeasurableSet
      {output : ℕ ×
        ((ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m))) | output.2.1 j ∈ X} :=
    hX.preimage ((measurable_pi_apply j).comp measurable_snd.fst)
  have hsuccess : MeasurableSet
      {output : ℕ ×
        ((ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m))) |
        ∀ j ∈ Finset.Icc 1 K, output.2.1 j ∈ X} := by
    have hfinite (s : Finset ℕ) : MeasurableSet
        {output : ℕ ×
          ((ℕ → EuclideanSpace ℝ (Fin n)) ×
            (ℕ → EuclideanSpace ℝ (Fin m))) |
          ∀ j ∈ s, output.2.1 j ∈ X} := by
      induction s using Finset.induction with
      | empty =>
          simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
            Set.ofPred_true, MeasurableSet.univ]
      | insert a s ha hs =>
          simpa only [Finset.forall_mem_insert, Set.ofPred_and] using
            (hcoordinate a).inter hs
    exact hfinite (Finset.Icc 1 K)
  -- Variable-index evaluation is measurable because the selector is countable.
  have hpoint : Measurable
      (fun output : ℕ ×
        ((ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m))) ↦
        output.2.1 (output.1 + 1)) := by
    apply measurable_from_prod_countable_right
    intro k
    exact (measurable_pi_apply (k + 1)).comp measurable_fst
  have hmultiplier : Measurable
      (fun output : ℕ ×
        ((ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m))) ↦
        output.2.2 (output.1 + 1)) := by
    apply measurable_from_prod_countable_right
    intro k
    exact (measurable_pi_apply (k + 1)).comp measurable_snd
  have hindex : MeasurableSet
      {output : ℕ ×
        ((ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m))) |
        output.1 ∈ Finset.Icc 1 (K - 1)} :=
    (Finset.Icc 1 (K - 1)).measurableSet.preimage measurable_fst
  have hresidual :=
    (KKT.measurable_residualExtension h).comp (hpoint.prodMk hmultiplier)
  unfold restrictedTrajectoryResidualSq
  exact (hresidual.pow_const 2).ennreal_ofReal.indicator (hindex.inter hsuccess)

/-- Evaluating the corrected trajectory normal form
on an actual attempt gives its success-restricted selected residual almost surely. -/
private lemma restrictedTrajectoryResidualSq_actual
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    (fun omega ↦ restrictedTrajectoryResidualSq h K X
        (restart.outputIndex i omega, pointMultiplierObservable restart i omega)) =ᵐ[ℙ]
      fun omega ↦ (restart.successEvent i).indicator
        (selectedAttemptResidualSq restart i) omega := by
  filter_upwards [outputIndex_mem_uniformRange restart i] with omega hindex
  -- The trajectory condition is exactly the public corrected success event.
  have hsuccess :
      (∀ j ∈ Finset.Icc 1 K, (restart.attempt i).point j omega ∈ X) ↔
        omega ∈ restart.successEvent i := by
    rw [restart.successEvent_eq_survivalEvent, mem_survivalEvent]
    simp only [Finset.mem_Icc, Set.mem_Icc]
  by_cases homega : omega ∈ restart.successEvent i
  · have hall := hsuccess.mpr homega
    have hselectedIndex : restart.outputIndex i omega + 1 ∈ Finset.Icc 1 K := by
      have hindexBounds := Finset.mem_Icc.mp hindex
      simp only [Finset.mem_Icc]
      omega
    have hselectedRegion :
        (restart.attempt i).point (restart.outputIndex i omega + 1) omega ∈
          h.region :=
      hXregion (hall _ hselectedIndex)
    have hpair :
        (restart.outputIndex i omega, pointMultiplierObservable restart i omega) ∈
          {output : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            output.1 ∈ Finset.Icc 1 (K - 1) ∧
              ∀ j ∈ Finset.Icc 1 K, output.2.1 j ∈ X} := by
      simpa only [Set.mem_ofPred_eq, pointMultiplierObservable] using ⟨hindex, hall⟩
    have hextension :
        KKT.residualExtension h
            ((restart.attempt i).point (restart.outputIndex i omega + 1) omega,
              (restart.attempt i).multiplier
                (restart.outputIndex i omega + 1) omega) =
          KKT.residual f c
            ((restart.attempt i).point (restart.outputIndex i omega + 1) omega)
            ((restart.attempt i).multiplier
              (restart.outputIndex i omega + 1) omega) :=
      KKT.residualExtension_eq h hselectedRegion
    unfold restrictedTrajectoryResidualSq
    rw [Set.indicator_of_mem hpair, Set.indicator_of_mem homega]
    unfold pointMultiplierObservable selectedAttemptResidualSq
    rw [hextension]
  · have hpair :
        (restart.outputIndex i omega, pointMultiplierObservable restart i omega) ∉
          {output : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            output.1 ∈ Finset.Icc 1 (K - 1) ∧
              ∀ j ∈ Finset.Icc 1 K, output.2.1 j ∈ X} := by
      intro hall
      apply homega
      apply hsuccess.mp
      simpa only [Set.mem_ofPred_eq, pointMultiplierObservable] using hall.2
    unfold restrictedTrajectoryResidualSq
    rw [Set.indicator_of_notMem hpair, Set.indicator_of_notMem homega]

/-- Mapping the right coordinate of a product measure
commutes with a measurable nonnegative integral. -/
private lemma lintegral_prod_map_right
    {E : Type*} [MeasurableSpace E]
    (mu : Measure ℕ) (g : Ω → E) (hg : AEMeasurable g ℙ)
    (F : ℕ × E → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂mu.prod (ℙ.map g)) =
      ∫⁻ z, F (z.1, g z.2) ∂mu.prod ℙ := by
  rw [Measure.map_congr hg.ae_eq_mk]
  refine (MeasureTheory.lintegral_prod_map_right mu _ hg.measurable_mk F hF).trans ?_
  apply lintegral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := mu)).ae hg.ae_eq_mk.symm] with z hz
  rw [hz]

/-- The corrected trajectory normal form on the
uniform product space is the terminal-survival restricted residual almost surely. -/
private lemma restrictedTrajectoryResidualSq_reference
    (K : ℕ) (hK : 2 ≤ K) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hXregion : X ⊆ h.region)
    (run : SPIDER.Correction.ScheduledRun h oracle ℙ x₀ multiplier₀ params K) :
    (fun output : ℕ × Ω ↦ restrictedTrajectoryResidualSq h K X
        (output.1,
          (fun k ↦ run.point k output.2, fun k ↦ run.multiplier k output.2))) =ᵐ[
        StochasticRun.UniformOutput.measure K hK ℙ]
      fun output ↦
        (Set.univ ×ˢ StochasticRun.Localization.survivalEvent run X K).indicator
        (fun output ↦ ENNReal.ofReal
          (KKT.residual f c
            (StochasticRun.UniformOutput.point run output)
            (StochasticRun.UniformOutput.multiplier run output) ^ 2)) output := by
  let p := StochasticRun.UniformOutput.indexLaw K hK
  have hpSupport : ∀ᵐ k ∂p.toMeasure, k ∈ Finset.Icc 1 (K - 1) := by
    rw [ae_iff_of_countable]
    intro k hkMeasure
    by_contra hk
    have hpZero : p k = 0 := by
      simp only [p, StochasticRun.UniformOutput.indexLaw,
        PMF.uniformOnFinset_apply, ite_eq_right hk]
    have hsingleton : p.toMeasure {k} = p k :=
      PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k)
    exact hkMeasure (hsingleton.trans hpZero)
  have hpSupportLifted :
      ∀ᵐ output ∂p.toMeasure.prod ℙ, output.1 ∈ Finset.Icc 1 (K - 1) :=
    (Measure.quasiMeasurePreserving_fst (μ := p.toMeasure) (ν := ℙ)).ae hpSupport
  change _ =ᵐ[p.toMeasure.prod ℙ] _
  filter_upwards [hpSupportLifted] with output hindex
  -- Both indicators use the same finite corrected point-membership tests.
  have hsuccess :
      (∀ j ∈ Finset.Icc 1 K, run.point j output.2 ∈ X) ↔
        output.2 ∈ StochasticRun.Localization.survivalEvent run X K := by
    rw [StochasticRun.Localization.mem_survivalEvent]
    simp only [Finset.mem_Icc, Set.mem_Icc]
  by_cases homega : output.2 ∈ StochasticRun.Localization.survivalEvent run X K
  · have hall := hsuccess.mpr homega
    have hselectedIndex : output.1 + 1 ∈ Finset.Icc 1 K := by
      have hindexBounds := Finset.mem_Icc.mp hindex
      simp only [Finset.mem_Icc]
      omega
    have hselectedRegion : run.point (output.1 + 1) output.2 ∈ h.region :=
      hXregion (hall _ hselectedIndex)
    have htrajectory :
        (output.1,
          (fun k ↦ run.point k output.2, fun k ↦ run.multiplier k output.2)) ∈
          {z : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            z.1 ∈ Finset.Icc 1 (K - 1) ∧
              ∀ j ∈ Finset.Icc 1 K, z.2.1 j ∈ X} := by
      simpa only [Set.mem_ofPred_eq] using ⟨hindex, hall⟩
    have hproduct :
        output ∈ Set.univ ×ˢ StochasticRun.Localization.survivalEvent run X K :=
      ⟨Set.mem_univ _, homega⟩
    have hextension :
        KKT.residualExtension h
            (run.point (output.1 + 1) output.2,
              run.multiplier (output.1 + 1) output.2) =
          KKT.residual f c (run.point (output.1 + 1) output.2)
            (run.multiplier (output.1 + 1) output.2) :=
      KKT.residualExtension_eq h hselectedRegion
    unfold restrictedTrajectoryResidualSq
    rw [Set.indicator_of_mem htrajectory, Set.indicator_of_mem hproduct,
      StochasticRun.UniformOutput.point_apply,
      StochasticRun.UniformOutput.multiplier_apply, hextension]
  · have htrajectory :
        (output.1,
          (fun k ↦ run.point k output.2, fun k ↦ run.multiplier k output.2)) ∉
          {z : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            z.1 ∈ Finset.Icc 1 (K - 1) ∧
              ∀ j ∈ Finset.Icc 1 K, z.2.1 j ∈ X} := by
      intro hall
      apply homega
      apply hsuccess.mp
      exact hall.2
    have hproduct :
        output ∉ Set.univ ×ˢ StochasticRun.Localization.survivalEvent run X K := by
      intro houtput
      exact homega houtput.2
    unfold restrictedTrajectoryResidualSq
    rw [Set.indicator_of_notMem htrajectory, Set.indicator_of_notMem hproduct]

/-- A fixed corrected attempt's success-restricted
selected residual has the canonical uniform-product integral. -/
private lemma successRestrictedSelectedResidual_eq
    (K : ℕ) (hK : 2 ≤ K) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    (∫⁻ omega in restart.successEvent i,
        selectedAttemptResidualSq restart i omega ∂ℙ) =
      ∫⁻ output in
          Set.univ ×ˢ StochasticRun.Localization.survivalEvent
            (restart.attempt i) X K,
        ENNReal.ofReal
          (KKT.residual f c
            (StochasticRun.UniformOutput.point (restart.attempt i) output)
            (StochasticRun.UniformOutput.multiplier (restart.attempt i) output) ^ 2)
        ∂StochasticRun.UniformOutput.measure K hK ℙ := by
  -- Transport the common trajectory integrand through selector independence.
  let muIndex := (StochasticRun.UniformOutput.indexLaw K hK).toMeasure
  let trajectory := pointMultiplierObservable restart i
  let integrand := restrictedTrajectoryResidualSq h K X
  have htrajectory : AEMeasurable trajectory ℙ :=
    aemeasurablePointMultiplierObservable restart i
  have hintegrand : Measurable integrand :=
    measurableRestrictedTrajectoryResidualSq h K X hX
  have htrajectoryLaw : ProbabilityTheory.HasLaw trajectory (ℙ.map trajectory) ℙ :=
    ⟨htrajectory, rfl⟩
  have hjointLaw : ProbabilityTheory.HasLaw
      (fun omega ↦ (restart.outputIndex i omega, trajectory omega))
      (muIndex.prod (ℙ.map trajectory)) ℙ :=
    (outputIndex_indep_pointMultiplierObservable restart i).hasLaw_prod
      (restart.outputIndex_hasLaw i) htrajectoryLaw
  have hsuccess : NullMeasurableSet (restart.successEvent i) ℙ := by
    rw [restart.successEvent_eq_survivalEvent]
    exact StochasticRun.Localization.nullMeasurableSet_survivalEvent
      (restart.attempt i) X hX K
  have hreferenceSuccess : NullMeasurableSet
      (Set.univ ×ˢ StochasticRun.Localization.survivalEvent
        (restart.attempt i) X K) (muIndex.prod ℙ) :=
    MeasurableSet.univ.nullMeasurableSet.prod
      (StochasticRun.Localization.nullMeasurableSet_survivalEvent
        (restart.attempt i) X hX K)
  calc
    (∫⁻ omega in restart.successEvent i,
        selectedAttemptResidualSq restart i omega ∂ℙ) =
        ∫⁻ omega, (restart.successEvent i).indicator
          (selectedAttemptResidualSq restart i) omega ∂ℙ :=
      (lintegral_indicator₀ hsuccess _).symm
    _ = ∫⁻ omega,
        integrand (restart.outputIndex i omega, trajectory omega) ∂ℙ := by
      exact lintegral_congr_ae
        (restrictedTrajectoryResidualSq_actual hXregion restart i).symm
    _ = ∫⁻ z, integrand z ∂muIndex.prod (ℙ.map trajectory) :=
      hjointLaw.lintegral_comp hintegrand.aemeasurable
    _ = ∫⁻ z, integrand (z.1, trajectory z.2) ∂muIndex.prod ℙ :=
      lintegral_prod_map_right muIndex trajectory htrajectory integrand hintegrand
    _ = ∫⁻ output,
        (Set.univ ×ˢ StochasticRun.Localization.survivalEvent
          (restart.attempt i) X K).indicator
          (fun output ↦ ENNReal.ofReal
            (KKT.residual f c
              (StochasticRun.UniformOutput.point (restart.attempt i) output)
              (StochasticRun.UniformOutput.multiplier (restart.attempt i) output) ^ 2))
          output ∂muIndex.prod ℙ := by
      exact lintegral_congr_ae
        (restrictedTrajectoryResidualSq_reference K hK X hXregion
          (restart.attempt i))
    _ = ∫⁻ output in
        Set.univ ×ˢ StochasticRun.Localization.survivalEvent
          (restart.attempt i) X K,
        ENNReal.ofReal
          (KKT.residual f c
            (StochasticRun.UniformOutput.point (restart.attempt i) output)
            (StochasticRun.UniformOutput.multiplier (restart.attempt i) output) ^ 2)
        ∂muIndex.prod ℙ :=
      lintegral_indicator₀ hreferenceSuccess _
    _ = ∫⁻ output in
        Set.univ ×ˢ StochasticRun.Localization.survivalEvent
          (restart.attempt i) X K,
        ENNReal.ofReal
          (KKT.residual f c
            (StochasticRun.UniformOutput.point (restart.attempt i) output)
            (StochasticRun.UniformOutput.multiplier (restart.attempt i) output) ^ 2)
        ∂StochasticRun.UniformOutput.measure K hK ℙ := by
      rfl

/-- Every fixed corrected attempt satisfies the
success-restricted residual estimate used by the first-success mixture. -/
private lemma successRestrictedSelectedResidual_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) (i : ℕ) :
    (∫⁻ omega in restart.successEvent i,
        selectedAttemptResidualSq restart i omega ∂ℙ) ≤
      ℙ (restart.successEvent i) *
        ENNReal.ofReal (stochasticComplexityConstant h oracle params /
          ((1 - confidence) * ((K : ℝ) - 1))) := by
  -- Bound the raw numerator, then insert the certified survival probability.
  let run := restart.attempt i
  let S := StochasticRun.Localization.survivalEvent run X K
  let C := stochasticComplexityConstant h oracle params
  let bound := ENNReal.ofReal (C / ((1 - confidence) * ((K : ℝ) - 1)))
  have hXregion : X ⊆ h.region := by
    intro x hx
    exact h_region.thickening_subset (Metric.self_subset_cthickening X hx)
  have htransport :
      (∫⁻ omega in restart.successEvent i,
          selectedAttemptResidualSq restart i omega ∂ℙ) =
        ∫⁻ output in Set.univ ×ˢ S,
          ENNReal.ofReal
            (KKT.residual f c
              (StochasticRun.UniformOutput.point run output)
              (StochasticRun.UniformOutput.multiplier run output) ^ 2)
          ∂StochasticRun.UniformOutput.measure K hK ℙ := by
    exact successRestrictedSelectedResidual_eq K hK X hX hXregion restart i
  have hnumerator :
      (∫⁻ output in Set.univ ×ˢ S,
          ENNReal.ofReal
            (KKT.residual f c
              (StochasticRun.UniformOutput.point run output)
              (StochasticRun.UniformOutput.multiplier run output) ^ 2)
          ∂StochasticRun.UniformOutput.measure K hK ℙ) ≤
        ENNReal.ofReal (C / ((K : ℝ) - 1)) := by
    exact StochasticRun.UniformOutput.survivalRestrictedResidualLIntegral_le
      K hK confidence X hX initial_mem run h_region
  have hsurvival : ENNReal.ofReal (1 - confidence) ≤ ℙ S :=
    StochasticRun.Localization.survivalProbability_ge K hK confidence
      confidence_pos X hX initial_mem run h_region
  have hKnat : 1 < K := by omega
  have hKreal : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnat
  have hdenominator : 0 < (K : ℝ) - 1 := by
    exact sub_pos.mpr hKreal
  have honeMinus : 0 < 1 - confidence := sub_pos.mpr confidence_lt_one
  have hnormalize :
      ENNReal.ofReal (C / ((K : ℝ) - 1)) =
        ENNReal.ofReal (1 - confidence) * bound := by
    rw [← ENNReal.ofReal_mul honeMinus.le]
    congr 1
    field_simp [honeMinus.ne', hdenominator.ne']
  calc
    (∫⁻ omega in restart.successEvent i,
        selectedAttemptResidualSq restart i omega ∂ℙ) =
        ∫⁻ output in Set.univ ×ˢ S,
          ENNReal.ofReal
            (KKT.residual f c
              (StochasticRun.UniformOutput.point run output)
              (StochasticRun.UniformOutput.multiplier run output) ^ 2)
          ∂StochasticRun.UniformOutput.measure K hK ℙ := htransport
    _ ≤ ENNReal.ofReal (C / ((K : ℝ) - 1)) := hnumerator
    _ = ENNReal.ofReal (1 - confidence) * bound := hnormalize
    _ ≤ ℙ S * bound := by
      simpa only [mul_comm] using mul_le_mul_left hsurvival bound
    _ = ℙ (restart.successEvent i) *
        ENNReal.ofReal (stochasticComplexityConstant h oracle params /
          ((1 - confidence) * ((K : ℝ) - 1))) := by
      rw [restart.successEvent_eq_survivalEvent]

/-- The indicator that a corrected trajectory
completes every localization test. -/
private noncomputable def trajectorySuccessWeight
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (output : ℕ ×
      ((ℕ → EuclideanSpace ℝ (Fin n)) ×
        (ℕ → EuclideanSpace ℝ (Fin m)))) : ℝ≥0∞ :=
  {z | ∀ j ∈ Finset.Icc 1 K, z.2.1 j ∈ X}.indicator (fun _ ↦ 1) output

/-- The corrected trajectory success indicator is
measurable. -/
private lemma measurableTrajectorySuccessWeight
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) :
    Measurable (trajectorySuccessWeight (n := n) (m := m) K X) := by
  -- Express completion as a finite intersection of coordinate events.
  have hcoordinate (j : ℕ) : MeasurableSet
      {output : ℕ ×
        ((ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m))) | output.2.1 j ∈ X} :=
    hX.preimage ((measurable_pi_apply j).comp measurable_snd.fst)
  have hsuccess : MeasurableSet
      {output : ℕ ×
        ((ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m))) |
        ∀ j ∈ Finset.Icc 1 K, output.2.1 j ∈ X} := by
    induction Finset.Icc 1 K using Finset.induction with
    | empty =>
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
          Set.ofPred_true, MeasurableSet.univ]
    | insert a s ha hs =>
        simpa only [Finset.forall_mem_insert, Set.ofPred_and] using
          (hcoordinate a).inter hs
  unfold trajectorySuccessWeight
  exact measurable_const.indicator hsuccess

/-- Trajectory completion evaluated on a corrected
attempt is its public success-event indicator. -/
private lemma trajectorySuccessWeight_actual
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) :
    trajectorySuccessWeight (n := n) (m := m) K X
        (restart.outputIndex i omega, pointMultiplierObservable restart i omega) =
      (restart.successEvent i).indicator (fun _ ↦ (1 : ℝ≥0∞)) omega := by
  -- Both indicators encode the same finite family of point-membership tests.
  have hsuccess :
      (∀ j ∈ Finset.Icc 1 K, (restart.attempt i).point j omega ∈ X) ↔
        omega ∈ restart.successEvent i := by
    rw [restart.successEvent_eq_survivalEvent, mem_survivalEvent]
    simp only [Finset.mem_Icc, Set.mem_Icc]
  by_cases homega : omega ∈ restart.successEvent i
  · have htrajectory :
        (restart.outputIndex i omega, pointMultiplierObservable restart i omega) ∈
          {z : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            ∀ j ∈ Finset.Icc 1 K, z.2.1 j ∈ X} := by
      simpa only [Set.mem_ofPred_eq, pointMultiplierObservable] using
        hsuccess.mpr homega
    unfold trajectorySuccessWeight
    rw [Set.indicator_of_mem htrajectory, Set.indicator_of_mem homega]
  · have htrajectory :
        (restart.outputIndex i omega, pointMultiplierObservable restart i omega) ∉
          {z : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            ∀ j ∈ Finset.Icc 1 K, z.2.1 j ∈ X} := by
      intro hall
      apply homega
      apply hsuccess.mp
      simpa only [Set.mem_ofPred_eq, pointMultiplierObservable] using hall
    unfold trajectorySuccessWeight
    rw [Set.indicator_of_notMem htrajectory, Set.indicator_of_notMem homega]

/-- One corrected attempt exposes its success weight
and success-restricted selected residual together. -/
private noncomputable def successResidualObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) : ℝ≥0∞ × ℝ≥0∞ :=
  ((restart.successEvent i).indicator (fun _ ↦ 1) omega,
    (restart.successEvent i).indicator (selectedAttemptResidualSq restart i) omega)

/-- Every corrected success-residual attempt
observable is almost-everywhere measurable. -/
private lemma aemeasurableSuccessResidualObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : AEMeasurable (successResidualObservable restart i) ℙ := by
  -- Use the trajectory normal form for the residual coordinate.
  have hsuccess : NullMeasurableSet (restart.successEvent i) ℙ := by
    rw [restart.successEvent_eq_survivalEvent]
    exact StochasticRun.Localization.nullMeasurableSet_survivalEvent
      (restart.attempt i) X hX K
  have hjoint : AEMeasurable
      (fun omega ↦ (restart.outputIndex i omega,
        pointMultiplierObservable restart i omega)) ℙ :=
    (restart.outputIndex_hasLaw i).aemeasurable.prodMk
      (aemeasurablePointMultiplierObservable restart i)
  have hrestricted : AEMeasurable
      (fun omega ↦ (restart.successEvent i).indicator
        (selectedAttemptResidualSq restart i) omega) ℙ :=
    ((measurableRestrictedTrajectoryResidualSq h K X hX).comp_aemeasurable
      hjoint).congr (restrictedTrajectoryResidualSq_actual hXregion restart i)
  unfold successResidualObservable
  exact (aemeasurable_const.indicator₀ hsuccess).prodMk hrestricted

/-- Corrected attemptwise success-residual
observables are mutually independent. -/
private lemma iIndepFun_successResidualObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X) :
    ProbabilityTheory.iIndepFun (fun i ↦ successResidualObservable restart i) ℙ := by
  -- Project and summarize each complete corrected attempt record measurably.
  let projectAttempt := fun z : AttemptObservable Ξ n m ↦
    (z.1, (z.2.2.1, z.2.2.2.1))
  let summarizeAttempt := fun z : ℕ ×
      ((ℕ → EuclideanSpace ℝ (Fin n)) ×
        (ℕ → EuclideanSpace ℝ (Fin m))) ↦
    (trajectorySuccessWeight (n := n) (m := m) K X z,
      restrictedTrajectoryResidualSq h K X z)
  have hproject : Measurable projectAttempt :=
    measurable_fst.prodMk
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst)
  have hsummarize : Measurable summarizeAttempt :=
    (measurableTrajectorySuccessWeight K X hX).prodMk
      (measurableRestrictedTrajectoryResidualSq h K X hX)
  have hindependent := restart.independent_attempt.comp
    (fun _ ↦ summarizeAttempt ∘ projectAttempt)
    (fun _ ↦ hsummarize.comp hproject)
  refine hindependent.congr fun i ↦ ?_
  filter_upwards [restrictedTrajectoryResidualSq_actual hXregion restart i] with
    omega hresidual
  -- The two computation lemmas recover the public attempt observable.
  simp only [Function.comp_apply, projectAttempt, summarizeAttempt]
  apply Prod.ext
  · exact trajectorySuccessWeight_actual restart i omega
  · exact hresidual

/-- The event that every corrected attempt before
`i` fails. -/
private def priorFailureEvent
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.range i, (restart.successEvent j)ᶜ

/-- A finite corrected first-acceptance fiber is the
intersection of all prior failures with current success. -/
private lemma firstAcceptedFiber_eq
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    {omega | restart.firstAccepted omega = (i : ℕ∞)} =
      priorFailureEvent restart i ∩ restart.successEvent i := by
  -- Rewrite the public hitting-time characterization as a finite intersection.
  ext omega
  rw [Set.mem_ofPred_eq, restart.firstAccepted_eq_coe_iff]
  simp only [priorFailureEvent, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_compl_iff, Finset.mem_range]
  tauto

/-- The indicator that every first coordinate of a
finite family vanishes. -/
private noncomputable def allFirstCoordinatesZeroWeight
    {ι : Type*} (z : ι → ℝ≥0∞ × ℝ≥0∞) : ℝ≥0∞ :=
  {z | ∀ j, (z j).1 = 0}.indicator (fun _ ↦ 1) z

/-- The finite all-zero weight is measurable. -/
private lemma measurableAllFirstCoordinatesZeroWeight
    {ι : Type*} [Finite ι] :
    Measurable (allFirstCoordinatesZeroWeight (ι := ι)) := by
  -- The all-zero locus is a finite intersection of coordinate fibers.
  have hcoordinate (j : ι) : Measurable
      (fun z : ι → ℝ≥0∞ × ℝ≥0∞ ↦ (z j).1) :=
    measurable_fst.comp (measurable_pi_apply j)
  unfold allFirstCoordinatesZeroWeight
  apply measurable_const.indicator
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage (hcoordinate j)

/-- The indicator of failure of every corrected
attempt before `i`. -/
private noncomputable def priorFailureWeight
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) : ℝ≥0∞ :=
  (priorFailureEvent restart i).indicator (fun _ ↦ 1) omega

/-- The finite all-zero attempt weight equals the
public corrected prior-failure indicator. -/
private lemma allFirstCoordinatesZeroWeight_attempts
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) :
    allFirstCoordinatesZeroWeight
        (fun j : ↑(Finset.range i) ↦ successResidualObservable restart j omega) =
      priorFailureWeight restart i omega := by
  -- Compare both indicators through failure of every earlier attempt.
  classical
  by_cases hprior : omega ∈ priorFailureEvent restart i
  · have hfail : ∀ j ∈ Finset.range i, omega ∉ restart.successEvent j := by
      simpa only [priorFailureEvent, Set.mem_iInter, Set.mem_compl_iff] using hprior
    have hsummary :
        (fun j : ↑(Finset.range i) ↦ successResidualObservable restart j omega) ∈
          {z | ∀ j, (z j).1 = 0} := by
      intro j
      unfold successResidualObservable
      change (restart.successEvent j).indicator (fun _ ↦ (1 : ℝ≥0∞)) omega = 0
      rw [Set.indicator_of_notMem (hfail j j.property)]
    unfold allFirstCoordinatesZeroWeight priorFailureWeight
    rw [Set.indicator_of_mem hsummary, Set.indicator_of_mem hprior]
  · have hsummary :
        (fun j : ↑(Finset.range i) ↦ successResidualObservable restart j omega) ∉
          {z | ∀ j, (z j).1 = 0} := by
      intro hall
      apply hprior
      simp only [priorFailureEvent, Set.mem_iInter, Set.mem_compl_iff]
      intro j hj hsuccess
      have hzero := hall ⟨j, hj⟩
      unfold successResidualObservable at hzero
      change (restart.successEvent j).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) omega = 0 at hzero
      rw [Set.indicator_of_mem hsuccess] at hzero
      exact one_ne_zero hzero
    unfold allFirstCoordinatesZeroWeight priorFailureWeight
    rw [Set.indicator_of_notMem hsummary, Set.indicator_of_notMem hprior]

/-- The corrected prior-failure weight is independent
of the current attempt's success-residual observable. -/
private lemma priorFailureWeight_indep_successResidualObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : ProbabilityTheory.IndepFun (priorFailureWeight restart i)
      (successResidualObservable restart i) ℙ := by
  -- Split mutual independence into the strict prefix and current singleton.
  classical
  have hdisjoint : Disjoint (Finset.range i) {i} := by simp
  have htuple :=
    (iIndepFun_successResidualObservable hX hXregion restart).indepFun_finset₀
    (Finset.range i) {i} hdisjoint
      (aemeasurableSuccessResidualObservable hX hXregion restart)
  have hprojected := htuple.comp
    measurableAllFirstCoordinatesZeroWeight
    (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩)
  refine hprojected.congr ?_ ?_
  · exact Filter.Eventually.of_forall fun omega ↦
      allFirstCoordinatesZeroWeight_attempts restart i omega
  · exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- The corrected prior-failure event is
null-measurable. -/
private lemma nullMeasurableSetPriorFailureEvent
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : NullMeasurableSet (priorFailureEvent restart i) ℙ := by
  -- Each earlier failure complements a corrected localization survival event.
  unfold priorFailureEvent
  apply (Finset.range i).nullMeasurableSet_biInter
  intro j hj
  rw [restart.successEvent_eq_survivalEvent]
  exact (StochasticRun.Localization.nullMeasurableSet_survivalEvent
    (restart.attempt j) X hX K).compl

/-- Every finite corrected first-acceptance fiber is
null-measurable. -/
private lemma nullMeasurableSetFirstAcceptedFiber
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    NullMeasurableSet {omega | restart.firstAccepted omega = (i : ℕ∞)} ℙ := by
  -- Use the prior-failure/current-success normal form.
  rw [firstAcceptedFiber_eq restart i]
  refine (nullMeasurableSetPriorFailureEvent hX restart i).inter ?_
  rw [restart.successEvent_eq_survivalEvent]
  exact StochasticRun.Localization.nullMeasurableSet_survivalEvent
    (restart.attempt i) X hX K

/-- On a finite first-acceptance fiber, the returned
corrected residual is the residual selected in that attempt. -/
private lemma returnedResidualSq_eq_selectedAttempt_onFiber
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω)
    (hfirst : restart.firstAccepted omega = (i : ℕ∞)) :
    ENNReal.ofReal
        (KKT.residual f c (restart.returnedPoint omega)
          (restart.returnedMultiplier omega) ^ 2) =
      selectedAttemptResidualSq restart i omega := by
  -- Normalize the defaulted finite index through the fiber equality.
  have hindex : (restart.firstAccepted omega).untopD 0 = i := by
    rw [hfirst]
    rfl
  rw [restart.returnedPoint_apply, restart.returnedMultiplier_apply]
  unfold selectedAttemptResidualSq
  rw [hindex]

/-- Prior failure times current success is the
indicator of the corresponding corrected first-acceptance fiber. -/
private lemma priorFailureWeight_mul_successWeight
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) :
    priorFailureWeight restart i omega *
        (successResidualObservable restart i omega).1 =
      {omega | restart.firstAccepted omega = (i : ℕ∞)}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) omega := by
  -- Resolve both event indicators through the fiber intersection.
  change priorFailureWeight restart i omega *
      (restart.successEvent i).indicator (fun _ ↦ (1 : ℝ≥0∞)) omega = _
  by_cases hprior : omega ∈ priorFailureEvent restart i
  · by_cases hsuccess : omega ∈ restart.successEvent i
    · have hfiber :
          omega ∈ {omega | restart.firstAccepted omega = (i : ℕ∞)} := by
        rw [firstAcceptedFiber_eq restart i]
        exact ⟨hprior, hsuccess⟩
      unfold priorFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_mem hsuccess,
        Set.indicator_of_mem hfiber, one_mul]
    · have hnotFiber :
          omega ∉ {omega | restart.firstAccepted omega = (i : ℕ∞)} := by
        rw [firstAcceptedFiber_eq restart i]
        exact fun hfiber ↦ hsuccess hfiber.2
      unfold priorFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_notMem hsuccess,
        Set.indicator_of_notMem hnotFiber, mul_zero]
  · have hnotFiber :
        omega ∉ {omega | restart.firstAccepted omega = (i : ℕ∞)} := by
      rw [firstAcceptedFiber_eq restart i]
      exact fun hfiber ↦ hprior hfiber.1
    unfold priorFailureWeight
    rw [Set.indicator_of_notMem hprior, Set.indicator_of_notMem hnotFiber,
      zero_mul]

/-- Prior failure times the current restricted
residual is the returned residual restricted to that corrected fiber. -/
private lemma priorFailureWeight_mul_successResidual
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) :
    priorFailureWeight restart i omega *
        (successResidualObservable restart i omega).2 =
      {omega | restart.firstAccepted omega = (i : ℕ∞)}.indicator
        (fun omega ↦ ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint omega)
            (restart.returnedMultiplier omega) ^ 2)) omega := by
  -- On the fiber identify the returned attempt; off it one factor is zero.
  change priorFailureWeight restart i omega *
      (restart.successEvent i).indicator
        (selectedAttemptResidualSq restart i) omega = _
  by_cases hprior : omega ∈ priorFailureEvent restart i
  · by_cases hsuccess : omega ∈ restart.successEvent i
    · have hfiber :
          omega ∈ {omega | restart.firstAccepted omega = (i : ℕ∞)} := by
        rw [firstAcceptedFiber_eq restart i]
        exact ⟨hprior, hsuccess⟩
      unfold priorFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_mem hsuccess,
        Set.indicator_of_mem hfiber, one_mul]
      exact (returnedResidualSq_eq_selectedAttempt_onFiber
        restart i omega hfiber).symm
    · have hnotFiber :
          omega ∉ {omega | restart.firstAccepted omega = (i : ℕ∞)} := by
        rw [firstAcceptedFiber_eq restart i]
        exact fun hfiber ↦ hsuccess hfiber.2
      unfold priorFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_notMem hsuccess,
        Set.indicator_of_notMem hnotFiber, mul_zero]
  · have hnotFiber :
        omega ∉ {omega | restart.firstAccepted omega = (i : ℕ∞)} := by
      rw [firstAcceptedFiber_eq restart i]
      exact fun hfiber ↦ hprior hfiber.1
    unfold priorFailureWeight
    rw [Set.indicator_of_notMem hprior, Set.indicator_of_notMem hnotFiber,
      zero_mul]

/-- A corrected success-restricted attempt bound
transfers to its first-acceptance fiber. -/
private lemma firstAcceptedFiberResidual_le
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (bound : ℝ≥0∞)
    (hfixed :
      (∫⁻ omega in restart.successEvent i,
          selectedAttemptResidualSq restart i omega ∂ℙ) ≤
        ℙ (restart.successEvent i) * bound) :
    (∫⁻ omega in {omega | restart.firstAccepted omega = (i : ℕ∞)},
        ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint omega)
            (restart.returnedMultiplier omega) ^ 2) ∂ℙ) ≤
      ℙ {omega | restart.firstAccepted omega = (i : ℕ∞)} * bound := by
  -- Factor prior failure from current success and residual using independence.
  have hpriorNull := nullMeasurableSetPriorFailureEvent hX restart i
  have hfiberNull := nullMeasurableSetFirstAcceptedFiber hX restart i
  have hsuccessNull : NullMeasurableSet (restart.successEvent i) ℙ := by
    rw [restart.successEvent_eq_survivalEvent]
    exact StochasticRun.Localization.nullMeasurableSet_survivalEvent
      (restart.attempt i) X hX K
  have hpriorMeas : AEMeasurable (priorFailureWeight restart i) ℙ := by
    unfold priorFailureWeight
    exact aemeasurable_const.indicator₀ hpriorNull
  have hcurrentMeas :=
    aemeasurableSuccessResidualObservable hX hXregion restart i
  have hindependent :=
    priorFailureWeight_indep_successResidualObservable hX hXregion restart i
  have hfactorResidual :
      (∫⁻ omega, priorFailureWeight restart i omega *
          (successResidualObservable restart i omega).2 ∂ℙ) =
        (∫⁻ omega, priorFailureWeight restart i omega ∂ℙ) *
          ∫⁻ omega, (successResidualObservable restart i omega).2 ∂ℙ :=
    ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      hpriorMeas hcurrentMeas.snd
        (hindependent.comp measurable_id measurable_snd)
  have hfactorSuccess :
      (∫⁻ omega, priorFailureWeight restart i omega *
          (successResidualObservable restart i omega).1 ∂ℙ) =
        (∫⁻ omega, priorFailureWeight restart i omega ∂ℙ) *
          ∫⁻ omega, (successResidualObservable restart i omega).1 ∂ℙ :=
    ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      hpriorMeas hcurrentMeas.fst
        (hindependent.comp measurable_id measurable_fst)
  have hcurrentResidualIntegral :
      (∫⁻ omega, (successResidualObservable restart i omega).2 ∂ℙ) =
        ∫⁻ omega in restart.successEvent i,
          selectedAttemptResidualSq restart i omega ∂ℙ := by
    unfold successResidualObservable
    exact lintegral_indicator₀ hsuccessNull _
  have hcurrentSuccessIntegral :
      (∫⁻ omega, (successResidualObservable restart i omega).1 ∂ℙ) =
        ℙ (restart.successEvent i) := by
    unfold successResidualObservable
    exact lintegral_indicator_one₀ hsuccessNull
  have hmeasureFiber :
      ℙ {omega | restart.firstAccepted omega = (i : ℕ∞)} =
        (∫⁻ omega, priorFailureWeight restart i omega ∂ℙ) *
          ℙ (restart.successEvent i) := by
    calc
      ℙ {omega | restart.firstAccepted omega = (i : ℕ∞)} =
          ∫⁻ omega,
            {omega | restart.firstAccepted omega = (i : ℕ∞)}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) omega ∂ℙ :=
        (lintegral_indicator_one₀ hfiberNull).symm
      _ = ∫⁻ omega, priorFailureWeight restart i omega *
          (successResidualObservable restart i omega).1 ∂ℙ := by
        apply lintegral_congr
        intro omega
        exact (priorFailureWeight_mul_successWeight restart i omega).symm
      _ = (∫⁻ omega, priorFailureWeight restart i omega ∂ℙ) *
          ∫⁻ omega, (successResidualObservable restart i omega).1 ∂ℙ :=
        hfactorSuccess
      _ = (∫⁻ omega, priorFailureWeight restart i omega ∂ℙ) *
          ℙ (restart.successEvent i) := by
        rw [hcurrentSuccessIntegral]
  -- Apply the fixed numerator estimate between the two factorizations.
  calc
    (∫⁻ omega in {omega | restart.firstAccepted omega = (i : ℕ∞)},
        ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint omega)
            (restart.returnedMultiplier omega) ^ 2) ∂ℙ) =
        ∫⁻ omega,
          {omega | restart.firstAccepted omega = (i : ℕ∞)}.indicator
            (fun omega ↦ ENNReal.ofReal
              (KKT.residual f c (restart.returnedPoint omega)
                (restart.returnedMultiplier omega) ^ 2)) omega ∂ℙ :=
      (lintegral_indicator₀ hfiberNull _).symm
    _ = ∫⁻ omega, priorFailureWeight restart i omega *
        (successResidualObservable restart i omega).2 ∂ℙ := by
      apply lintegral_congr
      intro omega
      exact (priorFailureWeight_mul_successResidual restart i omega).symm
    _ = (∫⁻ omega, priorFailureWeight restart i omega ∂ℙ) *
        ∫⁻ omega, (successResidualObservable restart i omega).2 ∂ℙ :=
      hfactorResidual
    _ = (∫⁻ omega, priorFailureWeight restart i omega ∂ℙ) *
        (∫⁻ omega in restart.successEvent i,
          selectedAttemptResidualSq restart i omega ∂ℙ) := by
      rw [hcurrentResidualIntegral]
    _ ≤ (∫⁻ omega, priorFailureWeight restart i omega ∂ℙ) *
        (ℙ (restart.successEvent i) * bound) :=
      mul_le_mul_right hfixed _
    _ = ((∫⁻ omega, priorFailureWeight restart i omega ∂ℙ) *
        ℙ (restart.successEvent i)) * bound :=
      (mul_assoc _ _ _).symm
    _ = ℙ {omega | restart.firstAccepted omega = (i : ℕ∞)} * bound := by
      rw [← hmeasureFiber]

/-- Uniform corrected success-restricted bounds pass
through the almost-surely terminating first-success mixture. -/
private lemma residualMeanSquare_le_of_successRestricted
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (bound : ℝ≥0∞)
    (htermination : ∀ᵐ omega ∂ℙ, restart.firstAccepted omega ≠ ⊤)
    (hfixed : ∀ i,
      (∫⁻ omega in restart.successEvent i,
          selectedAttemptResidualSq restart i omega ∂ℙ) ≤
        ℙ (restart.successEvent i) * bound) :
    KKT.Stochastic.residualMeanSquare ℙ f c
      restart.returnedPoint restart.returnedMultiplier ≤ bound := by
  -- Finite first-acceptance fibers are pairwise disjoint.
  have hdisjoint : Pairwise fun i j : ℕ ↦
      Disjoint {omega | restart.firstAccepted omega = (i : ℕ∞)}
        {omega | restart.firstAccepted omega = (j : ℕ∞)} := by
    intro i j hij
    rw [Set.disjoint_left]
    intro omega hi hj
    apply hij
    apply ENat.natCast_inj.mp
    exact hi.symm.trans hj
  have haedisjoint : Pairwise fun i j : ℕ ↦
      AEDisjoint ℙ {omega | restart.firstAccepted omega = (i : ℕ∞)}
        {omega | restart.firstAccepted omega = (j : ℕ∞)} :=
    hdisjoint.aedisjoint
  have hfiberNull (i : ℕ) :
      NullMeasurableSet
        {omega | restart.firstAccepted omega = (i : ℕ∞)} ℙ :=
    nullMeasurableSetFirstAcceptedFiber hX restart i
  -- Almost-sure termination makes the union of finite fibers conull.
  have hunionAE : ∀ᵐ omega ∂ℙ,
      omega ∈ ⋃ i : ℕ,
        {omega | restart.firstAccepted omega = (i : ℕ∞)} := by
    filter_upwards [htermination] with omega hfinite
    obtain ⟨i, hi⟩ :
        ∃ i : ℕ, restart.firstAccepted omega = (i : ℕ∞) := by
      cases hvalue : restart.firstAccepted omega using ENat.recTopCoe with
      | top => exact False.elim (hfinite hvalue)
      | coe i => exact ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hunionMeasure :
      ℙ (⋃ i : ℕ,
        {omega | restart.firstAccepted omega = (i : ℕ∞)}) = 1 := by
    calc
      ℙ (⋃ i : ℕ,
          {omega | restart.firstAccepted omega = (i : ℕ∞)}) =
          ℙ Set.univ :=
        measure_congr (Filter.eventuallyEqSet_univ.mpr hunionAE)
      _ = 1 := measure_univ
  -- Decompose the residual integral over the conull disjoint union.
  calc
    KKT.Stochastic.residualMeanSquare ℙ f c
        restart.returnedPoint restart.returnedMultiplier =
        ∫⁻ omega, ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint omega)
            (restart.returnedMultiplier omega) ^ 2) ∂ℙ := by
      rw [KKT.Stochastic.residualMeanSquare_def]
    _ = ∫⁻ omega in
          ⋃ i : ℕ, {omega | restart.firstAccepted omega = (i : ℕ∞)},
        ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint omega)
            (restart.returnedMultiplier omega) ^ 2) ∂ℙ := by
      rw [Measure.restrict_eq_self_of_ae_mem hunionAE]
    _ = ∑' i : ℕ,
        ∫⁻ omega in {omega | restart.firstAccepted omega = (i : ℕ∞)},
          ENNReal.ofReal
            (KKT.residual f c (restart.returnedPoint omega)
              (restart.returnedMultiplier omega) ^ 2) ∂ℙ :=
      lintegral_iUnion₀ hfiberNull haedisjoint _
    _ ≤ ∑' i : ℕ,
        ℙ {omega | restart.firstAccepted omega = (i : ℕ∞)} * bound :=
      ENNReal.tsum_le_tsum fun i ↦
        firstAcceptedFiberResidual_le hX hXregion restart i bound (hfixed i)
    _ = (∑' i : ℕ,
        ℙ {omega | restart.firstAccepted omega = (i : ℕ∞)}) * bound :=
      ENNReal.tsum_mul_right
    _ = ℙ (⋃ i : ℕ,
        {omega | restart.firstAccepted omega = (i : ℕ∞)}) * bound := by
      rw [measure_iUnion₀ haedisjoint hfiberNull]
    _ = 1 * bound := by rw [hunionMeasure]
    _ = bound := one_mul bound

/-- The primal point selected inside one fixed
corrected attempt. -/
private noncomputable def selectedAttemptPoint
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) : EuclideanSpace ℝ (Fin n) :=
  (restart.attempt i).point (restart.outputIndex i omega + 1) omega

/-- The multiplier selected inside one fixed
corrected attempt. -/
private noncomputable def selectedAttemptMultiplier
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (omega : Ω) : EuclideanSpace ℝ (Fin m) :=
  (restart.attempt i).multiplier (restart.outputIndex i omega + 1) omega

/-- A fixed corrected attempt's selected primal
point is almost-everywhere measurable. -/
private lemma aemeasurableSelectedAttemptPoint
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : AEMeasurable (selectedAttemptPoint restart i) ℙ := by
  -- Evaluate the measurable point trajectory at the independent countable selector.
  have hjoint : AEMeasurable
      (fun omega ↦ (restart.outputIndex i omega,
        pointMultiplierObservable restart i omega)) ℙ :=
    (restart.outputIndex_hasLaw i).aemeasurable.prodMk
      (aemeasurablePointMultiplierObservable restart i)
  have hevaluate : Measurable
      (fun output : ℕ ×
        ((ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m))) ↦
        output.2.1 (output.1 + 1)) := by
    apply measurable_from_prod_countable_right
    intro k
    exact (measurable_pi_apply (k + 1)).comp measurable_fst
  unfold selectedAttemptPoint
  exact hevaluate.comp_aemeasurable hjoint

/-- A fixed corrected attempt's selected multiplier
is almost-everywhere measurable. -/
private lemma aemeasurableSelectedAttemptMultiplier
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : AEMeasurable (selectedAttemptMultiplier restart i) ℙ := by
  -- Evaluate the measurable multiplier trajectory at the same selector.
  have hjoint : AEMeasurable
      (fun omega ↦ (restart.outputIndex i omega,
        pointMultiplierObservable restart i omega)) ℙ :=
    (restart.outputIndex_hasLaw i).aemeasurable.prodMk
      (aemeasurablePointMultiplierObservable restart i)
  have hevaluate : Measurable
      (fun output : ℕ ×
        ((ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m))) ↦
        output.2.2 (output.1 + 1)) := by
    apply measurable_from_prod_countable_right
    intro k
    exact (measurable_pi_apply (k + 1)).comp measurable_snd
  unfold selectedAttemptMultiplier
  exact hevaluate.comp_aemeasurable hjoint

/-- Almost-sure termination makes the union of all
finite corrected first-acceptance fibers conull. -/
private lemma firstAcceptedFiberUnion_ae
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (htermination : ∀ᵐ omega ∂ℙ, restart.firstAccepted omega ≠ ⊤) :
    ∀ᵐ omega ∂ℙ,
      omega ∈ ⋃ i : ℕ, {omega | restart.firstAccepted omega = (i : ℕ∞)} := by
  -- Every non-top extended natural is the coercion of a natural index.
  filter_upwards [htermination] with omega hfinite
  cases hvalue : restart.firstAccepted omega using ENat.recTopCoe with
  | top => exact False.elim (hfinite hvalue)
  | coe i => exact Set.mem_iUnion.mpr ⟨i, hvalue⟩

/-- The returned corrected primal point is
almost-everywhere measurable under almost-sure termination. -/
private lemma aemeasurableReturnedPoint
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (htermination : ∀ᵐ omega ∂ℙ, restart.firstAccepted omega ≠ ⊤) :
    AEMeasurable restart.returnedPoint ℙ := by
  -- Glue the fixed-attempt selected points over the first-acceptance fibers.
  let sets : ℕ → Set Ω := fun i ↦
    {omega | restart.firstAccepted omega = (i : ℕ∞)}
  have hsets (i : ℕ) : NullMeasurableSet (sets i) ℙ :=
    nullMeasurableSetFirstAcceptedFiber hX restart i
  have hcover : ∀ᵐ omega ∂ℙ, omega ∈ ⋃ i, sets i :=
    firstAcceptedFiberUnion_ae restart htermination
  have heq (i : ℕ) (omega : Ω) (homega : omega ∈ sets i) :
      restart.returnedPoint omega = selectedAttemptPoint restart i omega := by
    have hindex : (restart.firstAccepted omega).untopD 0 = i := by
      rw [homega]
      rfl
    rw [restart.returnedPoint_apply]
    unfold selectedAttemptPoint
    rw [hindex]
  exact MeasureTheory.aemeasurable_of_eq_on_countable_cover sets hsets hcover
    (selectedAttemptPoint restart) restart.returnedPoint
    (aemeasurableSelectedAttemptPoint restart) heq

/-- The returned corrected multiplier is
almost-everywhere measurable under almost-sure termination. -/
private lemma aemeasurableReturnedMultiplier
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (htermination : ∀ᵐ omega ∂ℙ, restart.firstAccepted omega ≠ ⊤) :
    AEMeasurable restart.returnedMultiplier ℙ := by
  -- Glue the fixed-attempt selected multipliers over the same fibers.
  let sets : ℕ → Set Ω := fun i ↦
    {omega | restart.firstAccepted omega = (i : ℕ∞)}
  have hsets (i : ℕ) : NullMeasurableSet (sets i) ℙ :=
    nullMeasurableSetFirstAcceptedFiber hX restart i
  have hcover : ∀ᵐ omega ∂ℙ, omega ∈ ⋃ i, sets i :=
    firstAcceptedFiberUnion_ae restart htermination
  have heq (i : ℕ) (omega : Ω) (homega : omega ∈ sets i) :
      restart.returnedMultiplier omega =
        selectedAttemptMultiplier restart i omega := by
    have hindex : (restart.firstAccepted omega).untopD 0 = i := by
      rw [homega]
      rfl
    rw [restart.returnedMultiplier_apply]
    unfold selectedAttemptMultiplier
    rw [hindex]
  exact MeasureTheory.aemeasurable_of_eq_on_countable_cover sets hsets hcover
    (selectedAttemptMultiplier restart) restart.returnedMultiplier
    (aemeasurableSelectedAttemptMultiplier restart) heq

/-- The first accepted corrected pair is measurable
and inherits the uniform successful-attempt residual bound. -/
theorem returnedPairResidualBounds
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    AEMeasurable restart.returnedPoint ℙ ∧
      AEMeasurable restart.returnedMultiplier ℙ ∧
      KKT.Stochastic.residualMeanSquare ℙ f c
          restart.returnedPoint restart.returnedMultiplier ≤
        ENNReal.ofReal (stochasticComplexityConstant h oracle params /
          ((1 - confidence) * ((K : ℝ) - 1))) := by
  -- Termination glues output measurability and closes the first-success mixture.
  have htermination := terminatesAE confidence confidence_pos confidence_lt_one
    hX initial_mem restart h_region
  have hXregion : X ⊆ h.region := by
    intro x hx
    exact h_region.thickening_subset (Metric.self_subset_cthickening X hx)
  have hpoint := aemeasurableReturnedPoint hX restart htermination
  have hmultiplier := aemeasurableReturnedMultiplier hX restart htermination
  have hfixed (i : ℕ) := successRestrictedSelectedResidual_le K hK confidence
    confidence_pos confidence_lt_one X hX initial_mem restart h_region i
  have hresidual := residualMeanSquare_le_of_successRestricted hX hXregion restart
    (ENNReal.ofReal (stochasticComplexityConstant h oracle params /
      ((1 - confidence) * ((K : ℝ) - 1)))) htermination hfixed
  exact ⟨hpoint, hmultiplier, hresidual⟩

/-- Under corrected localization and the safeguarded restart,
the returned pair at the corrected threshold is stochastic `ε`-KKT. -/
theorem isApproximatePair_of_iterationBound
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X)
    (ε : ℝ≥0) (ε_pos : 0 < ε)
    (h_iterations : stochasticComplexityConstant h oracle params * ε⁻¹ ^ 2 ≤
      (1 - confidence) * ((K : ℝ) - 1)) :
    KKT.Stochastic.IsApproximatePair ℙ f c ε
      restart.returnedPoint restart.returnedMultiplier := by
  -- Obtain measurability and the corrected first-success residual rate together.
  have hreturned := returnedPairResidualBounds K hK confidence confidence_pos
    confidence_lt_one X hX initial_mem restart h_region
  have hepsilon : 0 < (ε : ℝ) := by
    exact_mod_cast ε_pos
  have hepsilonNe : (ε : ℝ) ≠ 0 := hepsilon.ne'
  have hKnat : 1 < K := by omega
  have hKreal : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnat
  have hdenominator :
      0 < (1 - confidence) * ((K : ℝ) - 1) :=
    mul_pos (sub_pos.mpr confidence_lt_one) (sub_pos.mpr hKreal)
  -- Divide the iteration threshold by its positive corrected denominator.
  have hrealRate :
      stochasticComplexityConstant h oracle params /
          ((1 - confidence) * ((K : ℝ) - 1)) ≤
        (ε : ℝ) ^ 2 := by
    apply (div_le_iff₀ hdenominator).2
    calc
      stochasticComplexityConstant h oracle params =
          (stochasticComplexityConstant h oracle params * (ε : ℝ)⁻¹ ^ 2) *
            (ε : ℝ) ^ 2 := by
        field_simp [hepsilonNe]
      _ ≤ ((1 - confidence) * ((K : ℝ) - 1)) * (ε : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h_iterations (sq_nonneg (ε : ℝ))
      _ = (ε : ℝ) ^ 2 *
          ((1 - confidence) * ((K : ℝ) - 1)) := by ring
  have hresidual :
      KKT.Stochastic.residualMeanSquare ℙ f c
          restart.returnedPoint restart.returnedMultiplier ≤
        (ε : ℝ≥0∞) ^ 2 := by
    calc
      KKT.Stochastic.residualMeanSquare ℙ f c
          restart.returnedPoint restart.returnedMultiplier ≤
          ENNReal.ofReal (stochasticComplexityConstant h oracle params /
            ((1 - confidence) * ((K : ℝ) - 1))) := hreturned.2.2
      _ ≤ ENNReal.ofReal ((ε : ℝ) ^ 2) :=
        ENNReal.ofReal_le_ofReal hrealRate
      _ = (ε : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.ofReal_pow (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]
  exact KKT.Stochastic.IsApproximatePair.of_residualMeanSquare_le
    hreturned.1 hreturned.2.1 hresidual

end SafeguardedRestart

end LALM.Correction

end
