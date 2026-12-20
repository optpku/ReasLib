/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.PMF.Uniform
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Restart
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticStoppedOutput
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticComplexity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# KKT residuals of safeguarded LALM restarts

For a single attempt, independence of the uniform selector identifies the
success-restricted squared KKT residual integral with its counterpart under
the uniform product law. On the event of first success at a given attempt,
independence across attempts factors out the probability of all earlier failures.
Summing over these events under almost-sure termination bounds the returned
residual by the uniform conditional bound for successful attempts.

The selected primal point and multiplier are almost everywhere measurable and
form a stochastic ε-KKT pair at the safeguarded iteration threshold.
-/

public section

open MeasureTheory
open LALM.StochasticRun.UniformOutput
open scoped BigOperators ENNReal NNReal

namespace LALM.SafeguardedRestart

open StochasticRun.Localization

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
variable {params : LALM.Parameters h x₀ multiplier₀}

/-- The squared residual selected within one fixed
restart attempt. -/
private noncomputable def selectedAttemptResidualSq
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal
    (KKT.residual f c
      ((restart.attempt i).point (restart.outputIndex i ω + 1) ω)
      ((restart.attempt i).multiplier (restart.outputIndex i ω + 1) ω) ^ 2)

omit [IsProbabilityMeasure ℙ] in
/-- Countably many almost-everywhere measurable
sections assemble into a product-space function. -/
private lemma aemeasurableIndexedProduct
    {E : Type*} [MeasurableSpace E] (μ : Measure ℕ)
    (g : ℕ → Ω → E) (hg : ∀ k, AEMeasurable (g k) ℙ) :
    AEMeasurable (fun output : ℕ × Ω ↦ g output.1 output.2) (μ.prod ℙ) := by
  -- Replace every section by a measurable version before assembling them.
  let g' : ℕ → Ω → E := fun k ↦ (hg k).mk (g k)
  have hg'Measurable (k : ℕ) : Measurable (g' k) :=
    (hg k).measurable_mk
  have hglobalMeasurable :
      Measurable (fun output : ℕ × Ω ↦ g' output.1 output.2) :=
    measurable_from_prod_countable_right hg'Measurable
  have hsections : ∀ᵐ ω ∂ℙ, ∀ k, g' k ω = g k ω := by
    apply ae_all_iff.mpr
    intro k
    exact (hg k).ae_eq_mk.symm
  have hlifted :
      ∀ᵐ output ∂μ.prod ℙ, ∀ k, g' k output.2 = g k output.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ℙ)).ae hsections
  have hglobalAE :
      (fun output : ℕ × Ω ↦ g' output.1 output.2) =ᵐ[μ.prod ℙ]
        fun output ↦ g output.1 output.2 := by
    filter_upwards [hlifted] with output houtput
    exact houtput output.1
  exact hglobalMeasurable.aemeasurable.congr hglobalAE

/-- The point and multiplier trajectories are the
components of an attempt needed by the residual calculation. -/
private noncomputable def pointMultiplierObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    (ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → EuclideanSpace ℝ (Fin m)) :=
  (fun k ↦ (restart.attempt i).point k ω,
    fun k ↦ (restart.attempt i).multiplier k ω)

/-- Each point-multiplier trajectory observable is
almost-everywhere measurable. -/
private lemma aemeasurablePointMultiplierObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : AEMeasurable (pointMultiplierObservable restart i) ℙ := by
  -- Assemble the two trajectories coordinatewise from the scheduled-run API.
  exact (aemeasurable_pi_iff.2 fun k ↦
    (restart.attempt i).aemeasurable_point k).prodMk
      (aemeasurable_pi_iff.2 fun k ↦
        (restart.attempt i).aemeasurable_multiplier k)

/-- The uniform selector is independent of the point
and multiplier trajectories of its attempt. -/
private lemma outputIndex_indep_pointMultiplierObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : ProbabilityTheory.IndepFun (restart.outputIndex i)
      (pointMultiplierObservable restart i) ℙ := by
  -- Project the required pair from the certified complete-attempt observable.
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

/-- An attempt selector lies almost surely in the
finite support of its prescribed uniform law. -/
private lemma outputIndex_mem_uniformRange
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    ∀ᵐ ω ∂ℙ, restart.outputIndex i ω ∈ Finset.Icc 1 (K - 1) := by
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

/-- The success-restricted residual as a measurable
function of an output index and point-multiplier trajectory. -/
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

/-- The trajectory-form success-restricted residual
is measurable. -/
private lemma measurableRestrictedTrajectoryResidualSq
    (h : EqualityConstrained.Regularity f c)
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) :
    Measurable (restrictedTrajectoryResidualSq h K X) := by
  -- The finite success condition is an intersection of measurable coordinates.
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
  -- Variable-index evaluation is measurable because the index is countable.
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

/-- Evaluating the trajectory normal form on an
actual attempt gives its success-restricted selected residual almost surely. -/
private lemma restrictedTrajectoryResidualSq_actual
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    (fun ω ↦ restrictedTrajectoryResidualSq h K X
        (restart.outputIndex i ω, pointMultiplierObservable restart i ω)) =ᵐ[ℙ]
      fun ω ↦ (restart.successEvent i).indicator
        (selectedAttemptResidualSq restart i) ω := by
  filter_upwards [outputIndex_mem_uniformRange restart i] with ω hindex
  have hsuccess :
      (∀ j ∈ Finset.Icc 1 K, (restart.attempt i).point j ω ∈ X) ↔
        ω ∈ restart.successEvent i := by
    rw [restart.successEvent_eq_survivalEvent,
      StochasticRun.Localization.mem_survivalEvent]
    simp only [Finset.mem_Icc, Set.mem_Icc]
  by_cases hω : ω ∈ restart.successEvent i
  · have hall := hsuccess.mpr hω
    have hselectedIndex : restart.outputIndex i ω + 1 ∈ Finset.Icc 1 K := by
      have hindexBounds := Finset.mem_Icc.mp hindex
      simp only [Finset.mem_Icc]
      omega
    have hselectedRegion :
        (restart.attempt i).point (restart.outputIndex i ω + 1) ω ∈ h.region :=
      hXregion (hall _ hselectedIndex)
    have hpair :
        (restart.outputIndex i ω, pointMultiplierObservable restart i ω) ∈
          {output : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            output.1 ∈ Finset.Icc 1 (K - 1) ∧
              ∀ j ∈ Finset.Icc 1 K, output.2.1 j ∈ X} := by
      simpa only [Set.mem_ofPred_eq, pointMultiplierObservable] using ⟨hindex, hall⟩
    have hextension := KKT.residualExtension_eq h
      (z := ((restart.attempt i).point (restart.outputIndex i ω + 1) ω,
        (restart.attempt i).multiplier (restart.outputIndex i ω + 1) ω))
      hselectedRegion
    unfold restrictedTrajectoryResidualSq
    rw [Set.indicator_of_mem hpair, Set.indicator_of_mem hω]
    unfold pointMultiplierObservable selectedAttemptResidualSq
    rw [hextension]
  · have hpair :
        (restart.outputIndex i ω, pointMultiplierObservable restart i ω) ∉
          {output : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            output.1 ∈ Finset.Icc 1 (K - 1) ∧
              ∀ j ∈ Finset.Icc 1 K, output.2.1 j ∈ X} := by
      intro hpair
      apply hω
      apply hsuccess.mp
      simpa only [Set.mem_ofPred_eq, pointMultiplierObservable] using hpair.2
    unfold restrictedTrajectoryResidualSq
    rw [Set.indicator_of_notMem hpair, Set.indicator_of_notMem hω]

/-- The indicator that a point-multiplier trajectory
completes all safeguarded iterations. -/
private noncomputable def trajectorySuccessWeight
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (output : ℕ ×
      ((ℕ → EuclideanSpace ℝ (Fin n)) ×
        (ℕ → EuclideanSpace ℝ (Fin m)))) : ℝ≥0∞ :=
  {z | ∀ j ∈ Finset.Icc 1 K, z.2.1 j ∈ X}.indicator (fun _ ↦ 1) output

/-- The trajectory success indicator is measurable. -/
private lemma measurableTrajectorySuccessWeight
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) :
    Measurable (trajectorySuccessWeight (n := n) (m := m) K X) := by
  -- Express completion as a finite intersection of measurable coordinate
  -- membership events, then take its constant indicator.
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

/-- On an actual attempt, trajectory completion is
the indicator of that attempt's success event. -/
private lemma trajectorySuccessWeight_actual
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    trajectorySuccessWeight (n := n) (m := m) K X
        (restart.outputIndex i ω, pointMultiplierObservable restart i ω) =
      (restart.successEvent i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  -- The owner completion theorem identifies the same finite point-membership
  -- condition used by the trajectory indicator.
  have hsuccess :
      (∀ j ∈ Finset.Icc 1 K, (restart.attempt i).point j ω ∈ X) ↔
        ω ∈ restart.successEvent i := by
    rw [restart.successEvent_eq_survivalEvent,
      StochasticRun.Localization.mem_survivalEvent]
    simp only [Finset.mem_Icc, Set.mem_Icc]
  by_cases hω : ω ∈ restart.successEvent i
  · have htrajectory :
        (restart.outputIndex i ω, pointMultiplierObservable restart i ω) ∈
          {z : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            ∀ j ∈ Finset.Icc 1 K, z.2.1 j ∈ X} := by
      simpa only [Set.mem_ofPred_eq, pointMultiplierObservable] using
        hsuccess.mpr hω
    unfold trajectorySuccessWeight
    rw [Set.indicator_of_mem htrajectory, Set.indicator_of_mem hω]
  · have htrajectory :
        (restart.outputIndex i ω, pointMultiplierObservable restart i ω) ∉
          {z : ℕ ×
            ((ℕ → EuclideanSpace ℝ (Fin n)) ×
              (ℕ → EuclideanSpace ℝ (Fin m))) |
            ∀ j ∈ Finset.Icc 1 K, z.2.1 j ∈ X} := by
      intro htrajectory
      apply hω
      apply hsuccess.mp
      simpa only [Set.mem_ofPred_eq, pointMultiplierObservable] using
        htrajectory
    unfold trajectorySuccessWeight
    rw [Set.indicator_of_notMem htrajectory, Set.indicator_of_notMem hω]

/-- Each attempt exposes its success weight together
with its success-restricted selected residual. -/
private noncomputable def successResidualObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : ℝ≥0∞ × ℝ≥0∞ :=
  ((restart.successEvent i).indicator (fun _ ↦ 1) ω,
    (restart.successEvent i).indicator (selectedAttemptResidualSq restart i) ω)

/-- Every success-residual attempt observable is
almost-everywhere measurable. -/
private lemma aemeasurableSuccessResidualObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : AEMeasurable (successResidualObservable restart i) ℙ := by
  -- Measurability of the first coordinate comes from the null-measurable
  -- success event; the trajectory normal form supplies the second coordinate.
  have hsuccess : NullMeasurableSet (restart.successEvent i) ℙ := by
    rw [restart.successEvent_eq_survivalEvent]
    exact StochasticRun.Localization.nullMeasurableSet_survivalEvent
      (restart.attempt i) X hX K
  have hjoint : AEMeasurable
      (fun ω ↦ (restart.outputIndex i ω,
        pointMultiplierObservable restart i ω)) ℙ :=
    (restart.outputIndex_hasLaw i).aemeasurable.prodMk
      (aemeasurablePointMultiplierObservable restart i)
  have hrestricted : AEMeasurable
      (fun ω ↦ (restart.successEvent i).indicator
        (selectedAttemptResidualSq restart i) ω) ℙ :=
    ((measurableRestrictedTrajectoryResidualSq h K X hX).comp_aemeasurable
      hjoint).congr (restrictedTrajectoryResidualSq_actual hXregion restart i)
  unfold successResidualObservable
  exact (aemeasurable_const.indicator₀ hsuccess).prodMk hrestricted

/-- The attemptwise success-residual observables are
mutually independent. -/
private lemma iIndepFun_successResidualObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X) :
    ProbabilityTheory.iIndepFun (fun i ↦ successResidualObservable restart i) ℙ := by
  -- Project each large complete-attempt record to the trajectory data used by
  -- the two-coordinate observable, keeping the record construction opaque.
  let projectAttempt := fun z :
      ℕ ×
        ((ℕ → ℕ → Ξ) ×
          (ℕ → EuclideanSpace ℝ (Fin n)) ×
          (ℕ → EuclideanSpace ℝ (Fin m)) ×
          (ℕ → EuclideanSpace ℝ (Fin n))) ↦
    (z.1, (z.2.2.1, z.2.2.2.1))
  let summarizeAttempt := fun z :
      ℕ ×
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
  filter_upwards [restrictedTrajectoryResidualSq_actual hXregion restart i] with ω hresidual
  -- The two trajectory computation lemmas identify the projected record with
  -- the public attempt observable pointwise.
  simp only [Function.comp_apply, projectAttempt, summarizeAttempt]
  apply Prod.ext
  · exact trajectorySuccessWeight_actual restart i ω
  · exact hresidual

/-- For a scheduled run with safeguard `X` contained in the regularity region, the
trajectory integrand agrees almost everywhere under the uniform output product law
with the selected squared KKT residual restricted to the survival event. -/
private lemma restrictedTrajectoryResidualSq_reference
    (K : ℕ) (hK : 2 ≤ K) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hXregion : X ⊆ h.region)
    (run : _root_.LALM.StochasticRun.ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K) :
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
  have hsuccess :
      (∀ j ∈ Finset.Icc 1 K, run.point j output.2 ∈ X) ↔
        output.2 ∈ StochasticRun.Localization.survivalEvent run X K := by
    rw [StochasticRun.Localization.mem_survivalEvent]
    simp only [Finset.mem_Icc, Set.mem_Icc]
  by_cases hω : output.2 ∈ StochasticRun.Localization.survivalEvent run X K
  · have hall := hsuccess.mpr hω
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
      ⟨Set.mem_univ _, hω⟩
    have hextension := KKT.residualExtension_eq h
      (z := (run.point (output.1 + 1) output.2,
        run.multiplier (output.1 + 1) output.2)) hselectedRegion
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
      intro htrajectory
      apply hω
      apply hsuccess.mp
      exact htrajectory.2
    have hproduct :
        output ∉ Set.univ ×ˢ StochasticRun.Localization.survivalEvent run X K := by
      intro houtput
      exact hω houtput.2
    unfold restrictedTrajectoryResidualSq
    rw [Set.indicator_of_notMem htrajectory, Set.indicator_of_notMem hproduct]

/-- Mapping the right coordinate of a product measure
commutes with integrating a measurable nonnegative function. -/
private lemma lintegral_prod_map_right
    {E : Type*} [MeasurableSpace E]
    (μ : Measure ℕ) (g : Ω → E) (hg : AEMeasurable g ℙ)
    (F : ℕ × E → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂μ.prod (ℙ.map g)) =
      ∫⁻ z, F (z.1, g z.2) ∂μ.prod ℙ := by
  -- Apply Tonelli on both sides and transport each measurable section by `g`.
  have hsection (k : ℕ) :
      AEMeasurable (fun y : E ↦ F (k, y)) (ℙ.map g) :=
    (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hcomposedSection (k : ℕ) :
      AEMeasurable (fun ω ↦ F (k, g ω)) ℙ :=
    (hsection k).comp_aemeasurable hg
  have hcomposed : AEMeasurable
      (fun z : ℕ × Ω ↦ F (z.1, g z.2)) (μ.prod ℙ) :=
    aemeasurableIndexedProduct μ (fun k ω ↦ F (k, g ω)) hcomposedSection
  calc
    (∫⁻ z, F z ∂μ.prod (ℙ.map g)) =
        ∫⁻ k, ∫⁻ y, F (k, y) ∂ℙ.map g ∂μ :=
      lintegral_prod F hF.aemeasurable
    _ = ∫⁻ k, ∫⁻ ω, F (k, g ω) ∂ℙ ∂μ := by
      apply lintegral_congr
      intro k
      exact lintegral_map' (hsection k) hg
    _ = ∫⁻ z, F (z.1, g z.2) ∂μ.prod ℙ :=
      (lintegral_prod _ hcomposed).symm

/-- A fixed attempt's success-restricted selected
residual has the same integral as the canonical uniform product output. -/
private lemma successRestrictedSelectedResidual_eq
    (K : ℕ) (hK : 2 ≤ K) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    (∫⁻ ω in restart.successEvent i,
        selectedAttemptResidualSq restart i ω ∂ℙ) =
      ∫⁻ output in
          Set.univ ×ˢ StochasticRun.Localization.survivalEvent
            (restart.attempt i) X K,
        ENNReal.ofReal
          (KKT.residual f c
            (StochasticRun.UniformOutput.point (restart.attempt i) output)
            (StochasticRun.UniformOutput.multiplier (restart.attempt i) output) ^ 2)
        ∂StochasticRun.UniformOutput.measure K hK ℙ := by
  -- Name the shared trajectory map and its integrand once for the law transport.
  let μindex := (StochasticRun.UniformOutput.indexLaw K hK).toMeasure
  let trajectory := pointMultiplierObservable restart i
  let integrand := restrictedTrajectoryResidualSq h K X
  have htrajectory : AEMeasurable trajectory ℙ :=
    aemeasurablePointMultiplierObservable restart i
  have hintegrand : Measurable integrand :=
    measurableRestrictedTrajectoryResidualSq h K X hX
  have htrajectoryLaw : ProbabilityTheory.HasLaw trajectory (ℙ.map trajectory) ℙ :=
    ⟨htrajectory, rfl⟩
  have hjointLaw : ProbabilityTheory.HasLaw
      (fun ω ↦ (restart.outputIndex i ω, trajectory ω))
      (μindex.prod (ℙ.map trajectory)) ℙ :=
    (outputIndex_indep_pointMultiplierObservable restart i).hasLaw_prod
      (restart.outputIndex_hasLaw i) htrajectoryLaw
  have hsuccess : NullMeasurableSet (restart.successEvent i) ℙ := by
    rw [restart.successEvent_eq_survivalEvent]
    exact StochasticRun.Localization.nullMeasurableSet_survivalEvent
      (restart.attempt i) X hX K
  have hreferenceSuccess : NullMeasurableSet
      (Set.univ ×ˢ StochasticRun.Localization.survivalEvent
        (restart.attempt i) X K) (μindex.prod ℙ) :=
    MeasurableSet.univ.nullMeasurableSet.prod
      (StochasticRun.Localization.nullMeasurableSet_survivalEvent
        (restart.attempt i) X hX K)
  -- Transport the common integrand through the joint law and the right-coordinate map.
  calc
    (∫⁻ ω in restart.successEvent i,
        selectedAttemptResidualSq restart i ω ∂ℙ) =
        ∫⁻ ω, (restart.successEvent i).indicator
          (selectedAttemptResidualSq restart i) ω ∂ℙ :=
      (lintegral_indicator₀ hsuccess _).symm
    _ = ∫⁻ ω, integrand (restart.outputIndex i ω, trajectory ω) ∂ℙ := by
      apply lintegral_congr_ae
      exact (restrictedTrajectoryResidualSq_actual hXregion restart i).symm
    _ = ∫⁻ z, integrand z ∂μindex.prod (ℙ.map trajectory) :=
      hjointLaw.lintegral_comp hintegrand.aemeasurable
    _ = ∫⁻ z, integrand (z.1, trajectory z.2) ∂μindex.prod ℙ :=
      lintegral_prod_map_right μindex trajectory htrajectory integrand hintegrand
    _ = ∫⁻ output,
        (Set.univ ×ˢ StochasticRun.Localization.survivalEvent
          (restart.attempt i) X K).indicator
          (fun output ↦ ENNReal.ofReal
            (KKT.residual f c
              (StochasticRun.UniformOutput.point (restart.attempt i) output)
              (StochasticRun.UniformOutput.multiplier (restart.attempt i) output) ^ 2))
          output ∂μindex.prod ℙ := by
      apply lintegral_congr_ae
      exact restrictedTrajectoryResidualSq_reference K hK X hXregion
        (restart.attempt i)
    _ = ∫⁻ output in
        Set.univ ×ˢ StochasticRun.Localization.survivalEvent
          (restart.attempt i) X K,
        ENNReal.ofReal
          (KKT.residual f c
            (StochasticRun.UniformOutput.point (restart.attempt i) output)
            (StochasticRun.UniformOutput.multiplier (restart.attempt i) output) ^ 2)
        ∂μindex.prod ℙ :=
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

/-- Every fixed attempt satisfies the required
success-restricted residual numerator bound. -/
private lemma successRestrictedSelectedResidual_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) (i : ℕ) :
    (∫⁻ ω in restart.successEvent i,
        selectedAttemptResidualSq restart i ω ∂ℙ) ≤
      ℙ (restart.successEvent i) *
        ENNReal.ofReal (StochasticComplexity.complexityConstant
          (LALM.stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          ((1 - confidence) * ((K : ℝ) - 1))) := by
  -- Use the fixed-attempt law bridge, then undo conditioning by its positive mass.
  let run := restart.attempt i
  let S := StochasticRun.Localization.survivalEvent run X K
  let numerator := ∫⁻ output in Set.univ ×ˢ S,
    ENNReal.ofReal
      (KKT.residual f c
        (StochasticRun.UniformOutput.point run output)
        (StochasticRun.UniformOutput.multiplier run output) ^ 2)
      ∂StochasticRun.UniformOutput.measure K hK ℙ
  let bound := ENNReal.ofReal (StochasticComplexity.complexityConstant
    (LALM.stochasticResidualConstant h params.delta params.beta params.rho
      params.multiplierBound) oracle.noiseLevel
    (Base.initialStepBound h params) (Base.errorStepConstant h params) /
    ((1 - confidence) * ((K : ℝ) - 1)))
  have htransport :
      (∫⁻ ω in restart.successEvent i,
          selectedAttemptResidualSq restart i ω ∂ℙ) = numerator := by
    have hXregion : X ⊆ h.region := fun x hx ↦
      h_region.thickening_subset (Metric.self_subset_cthickening X hx)
    exact successRestrictedSelectedResidual_eq K hK X hX hXregion restart i
  have hconditional :
      StochasticRun.UniformOutput.conditionalResidualMeanSquare run K hK X ≤ bound :=
    StochasticRun.UniformOutput.conditionalResidualMeanSquare_le K hK confidence
      confidence_pos confidence_lt_one X hX initial_mem run h_region
  have hsurvival : ENNReal.ofReal (1 - confidence) ≤ ℙ S :=
    StochasticRun.Localization.survivalProbability_ge K hK confidence confidence_pos
      X hX initial_mem run h_region
  have hsurvivalPos : ℙ S ≠ 0 := by
    apply ne_of_gt
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr confidence_lt_one)).trans_le hsurvival
  have hsurvivalFinite : ℙ S ≠ ⊤ := measure_ne_top ℙ S
  have hnumerator :
      numerator = ℙ S *
        StochasticRun.UniformOutput.conditionalResidualMeanSquare run K hK X := by
    calc
      numerator = 1 * numerator := (one_mul numerator).symm
      _ = (ℙ S * (ℙ S)⁻¹) * numerator := by
        rw [ENNReal.mul_inv_cancel hsurvivalPos hsurvivalFinite]
      _ = ℙ S * ((ℙ S)⁻¹ * numerator) := mul_assoc _ _ _
      _ = ℙ S *
          StochasticRun.UniformOutput.conditionalResidualMeanSquare run K hK X := by
        rw [StochasticRun.UniformOutput.conditionalResidualMeanSquare_eq_inv_mul_setLIntegral]
  calc
    (∫⁻ ω in restart.successEvent i,
        selectedAttemptResidualSq restart i ω ∂ℙ) = numerator := htransport
    _ = ℙ S *
        StochasticRun.UniformOutput.conditionalResidualMeanSquare run K hK X :=
      hnumerator
    _ ≤ ℙ S * bound := mul_le_mul_right hconditional (ℙ S)
    _ = ℙ (restart.successEvent i) * bound := by
      rw [restart.successEvent_eq_survivalEvent]

/-- A finite extended natural has the same value
under defaulted and proof-indexed removal of `⊤`. -/
private lemma enatUntopD_eq_untop (a : ℕ∞) (d : ℕ) (ha : a ≠ ⊤) :
    a.untopD d = a.untop ha := by
  -- The finite case is definitional, while the top case contradicts `ha`.
  cases a using ENat.recTopCoe with
  | top => exact False.elim (ha rfl)
  | coe k => rfl

/-- The returned squared residual is the residual
selected inside the stored first-accepted attempt. -/
private lemma returnedResidualSq_eq_selectedAttempt
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    ENNReal.ofReal
        (KKT.residual f c (restart.returnedPoint ω)
          (restart.returnedMultiplier ω) ^ 2) =
      selectedAttemptResidualSq restart ((restart.firstAccepted ω).untopD 0) ω := by
  -- Rewrite only through the public projections of the returned pair.
  rw [restart.returnedPoint_apply, restart.returnedMultiplier_apply]
  rfl

/-- On termination, the defaulted selected attempt
belongs to its success event. -/
private lemma selectedAttempt_mem_successEvent
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) (htermination : restart.firstAccepted ω ≠ ⊤) :
    ω ∈ restart.successEvent ((restart.firstAccepted ω).untopD 0) := by
  -- Replace the defaulted index by the finite index used by the owner theorem.
  rw [enatUntopD_eq_untop _ 0 htermination]
  exact restart.firstAccepted_mem_successEvent ω htermination

/-- The event that every attempt before `i` fails. -/
private def priorFailureEvent
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.range i, (restart.successEvent j)ᶜ

/-- A finite first-acceptance fiber is the
intersection of all prior failures with current success. -/
private lemma firstAcceptedFiber_eq
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    { ω | restart.firstAccepted ω = (i : WithTop ℕ) } =
      priorFailureEvent restart i ∩ restart.successEvent i := by
  -- Convert the pointwise hitting-time characterization into the finite
  -- intersection normal form used by the measure-theoretic proof.
  ext ω
  rw [Set.mem_ofPred_eq, restart.firstAccepted_eq_coe_iff]
  simp only [priorFailureEvent, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_compl_iff, Finset.mem_range]
  tauto

/-- The event that all first coordinates in a finite
family vanish, represented by its `ℝ≥0∞` indicator. -/
private noncomputable def allFirstCoordinatesZeroWeight
    {ι : Type*} (z : ι → ℝ≥0∞ × ℝ≥0∞) : ℝ≥0∞ :=
  {z | ∀ j, (z j).1 = 0}.indicator (fun _ ↦ 1) z

/-- The finite all-zero weight is measurable. -/
private lemma measurableAllFirstCoordinatesZeroWeight
    {ι : Type*} [Finite ι] :
    Measurable (allFirstCoordinatesZeroWeight (ι := ι)) := by
  -- The all-zero locus is a finite intersection of measurable coordinate fibers.
  have hcoordinate (j : ι) : Measurable
      (fun z : ι → ℝ≥0∞ × ℝ≥0∞ ↦ (z j).1) :=
    measurable_fst.comp (measurable_pi_apply j)
  unfold allFirstCoordinatesZeroWeight
  apply measurable_const.indicator
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage
      (hcoordinate j)

/-- The indicator of failure of every attempt before
`i`. -/
private noncomputable def priorFailureWeight
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (priorFailureEvent restart i).indicator (fun _ ↦ 1) ω

/-- The finite tuple all-zero weight agrees with the
public prior-failure indicator. -/
private lemma allFirstCoordinatesZeroWeight_attempts
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    allFirstCoordinatesZeroWeight
        (fun j : ↑(Finset.range i) ↦ successResidualObservable restart j ω) =
      priorFailureWeight restart i ω := by
  -- Compare both indicators through the same statement that every earlier
  -- success weight is zero.
  classical
  by_cases hprior : ω ∈ priorFailureEvent restart i
  · have hfail : ∀ j ∈ Finset.range i, ω ∉ restart.successEvent j := by
      simpa only [priorFailureEvent, Set.mem_iInter, Set.mem_compl_iff] using hprior
    have hsummary :
        (fun j : ↑(Finset.range i) ↦ successResidualObservable restart j ω) ∈
          {z | ∀ j, (z j).1 = 0} := by
      intro j
      unfold successResidualObservable
      change (restart.successEvent j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 0
      rw [Set.indicator_of_notMem (hfail j j.property)]
    unfold allFirstCoordinatesZeroWeight priorFailureWeight
    rw [Set.indicator_of_mem hsummary, Set.indicator_of_mem hprior]
  · have hsummary :
        (fun j : ↑(Finset.range i) ↦ successResidualObservable restart j ω) ∉
          {z | ∀ j, (z j).1 = 0} := by
      intro hall
      apply hprior
      simp only [priorFailureEvent, Set.mem_iInter, Set.mem_compl_iff]
      intro j hj hsuccess
      have hzero := hall ⟨j, hj⟩
      unfold successResidualObservable at hzero
      change (restart.successEvent j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 0 at hzero
      rw [Set.indicator_of_mem hsuccess] at hzero
      exact one_ne_zero hzero
    unfold allFirstCoordinatesZeroWeight priorFailureWeight
    rw [Set.indicator_of_notMem hsummary, Set.indicator_of_notMem hprior]

/-- The prior-failure indicator is independent of
the current attempt's success-residual observable. -/
private lemma priorFailureWeight_indep_successResidualObservable
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : ProbabilityTheory.IndepFun (priorFailureWeight restart i)
      (successResidualObservable restart i) ℙ := by
  -- Split the independent attempt family into the strict prefix and the
  -- singleton current attempt, then apply measurable coordinate summaries.
  classical
  have hrangeSingletonDisjoint : Disjoint (Finset.range i) {i} := by
    simp
  have htuple :=
    (iIndepFun_successResidualObservable hX hXregion restart).indepFun_finset₀
    (Finset.range i) {i} hrangeSingletonDisjoint
      (aemeasurableSuccessResidualObservable hX hXregion restart)
  have hprojected := htuple.comp
    measurableAllFirstCoordinatesZeroWeight
    (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩)
  refine hprojected.congr ?_ ?_
  · exact Filter.Eventually.of_forall fun ω ↦
      allFirstCoordinatesZeroWeight_attempts restart i ω
  · exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- The event of prior failure is null-measurable. -/
private lemma nullMeasurableSetPriorFailureEvent
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : NullMeasurableSet (priorFailureEvent restart i) ℙ := by
  -- Each earlier failure is the complement of a localization survival event.
  unfold priorFailureEvent
  apply (Finset.range i).nullMeasurableSet_biInter
  intro j hj
  rw [restart.successEvent_eq_survivalEvent]
  exact (StochasticRun.Localization.nullMeasurableSet_survivalEvent
    (restart.attempt j) X hX K).compl

/-- Every finite first-acceptance fiber is
null-measurable. -/
private lemma nullMeasurableSetFirstAcceptedFiber
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    NullMeasurableSet {ω | restart.firstAccepted ω = (i : WithTop ℕ)} ℙ := by
  -- Use the finite-intersection normal form and the public survival-event API.
  rw [firstAcceptedFiber_eq restart i]
  refine (nullMeasurableSetPriorFailureEvent hX restart i).inter ?_
  rw [restart.successEvent_eq_survivalEvent]
  exact StochasticRun.Localization.nullMeasurableSet_survivalEvent
    (restart.attempt i) X hX K

/-- On a finite first-acceptance fiber, the returned
residual is the residual selected in that fixed attempt. -/
private lemma returnedResidualSq_eq_selectedAttempt_onFiber
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) (hfirst : restart.firstAccepted ω = (i : WithTop ℕ)) :
    ENNReal.ofReal
        (KKT.residual f c (restart.returnedPoint ω)
          (restart.returnedMultiplier ω) ^ 2) =
      selectedAttemptResidualSq restart i ω := by
  -- First expose the stored selected attempt, then normalize its finite index.
  calc
    ENNReal.ofReal
        (KKT.residual f c (restart.returnedPoint ω)
          (restart.returnedMultiplier ω) ^ 2) =
        selectedAttemptResidualSq restart
          ((restart.firstAccepted ω).untopD 0) ω :=
      returnedResidualSq_eq_selectedAttempt restart ω
    _ = selectedAttemptResidualSq restart i ω := by
      have hindex : (restart.firstAccepted ω).untopD 0 = i := by
        rw [hfirst]
        rfl
      rw [hindex]

/-- Multiplying prior failure by current success is
the indicator of the corresponding finite first-acceptance fiber. -/
private lemma priorFailureWeight_mul_successWeight
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    priorFailureWeight restart i ω *
        (successResidualObservable restart i ω).1 =
      {ω | restart.firstAccepted ω = (i : WithTop ℕ)}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  -- Resolve the two event indicators; their conjunction is exactly the fiber.
  change priorFailureWeight restart i ω *
      (restart.successEvent i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = _
  by_cases hprior : ω ∈ priorFailureEvent restart i
  · by_cases hsuccess : ω ∈ restart.successEvent i
    · have hfiber : ω ∈ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} := by
        rw [firstAcceptedFiber_eq restart i]
        exact ⟨hprior, hsuccess⟩
      unfold priorFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_mem hsuccess,
        Set.indicator_of_mem hfiber, one_mul]
    · have hnotFiber : ω ∉ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} := by
        rw [firstAcceptedFiber_eq restart i]
        exact fun hfiber ↦ hsuccess hfiber.2
      unfold priorFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_notMem hsuccess,
        Set.indicator_of_notMem hnotFiber, mul_zero]
  · have hnotFiber : ω ∉ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} := by
      rw [firstAcceptedFiber_eq restart i]
      exact fun hfiber ↦ hprior hfiber.1
    unfold priorFailureWeight
    rw [Set.indicator_of_notMem hprior, Set.indicator_of_notMem hnotFiber,
      zero_mul]

/-- Multiplying prior failure by the current
success-restricted residual is the returned residual restricted to that fiber. -/
private lemma priorFailureWeight_mul_successResidual
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    priorFailureWeight restart i ω *
        (successResidualObservable restart i ω).2 =
      {ω | restart.firstAccepted ω = (i : WithTop ℕ)}.indicator
        (fun ω ↦ ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint ω)
            (restart.returnedMultiplier ω) ^ 2)) ω := by
  -- On the conjunction, identify the returned attempt; off it, one factor is zero.
  change priorFailureWeight restart i ω *
      (restart.successEvent i).indicator
        (selectedAttemptResidualSq restart i) ω = _
  by_cases hprior : ω ∈ priorFailureEvent restart i
  · by_cases hsuccess : ω ∈ restart.successEvent i
    · have hfiber : ω ∈ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} := by
        rw [firstAcceptedFiber_eq restart i]
        exact ⟨hprior, hsuccess⟩
      unfold priorFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_mem hsuccess,
        Set.indicator_of_mem hfiber, one_mul]
      exact (returnedResidualSq_eq_selectedAttempt_onFiber restart i ω hfiber).symm
    · have hnotFiber : ω ∉ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} := by
        rw [firstAcceptedFiber_eq restart i]
        exact fun hfiber ↦ hsuccess hfiber.2
      unfold priorFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_notMem hsuccess,
        Set.indicator_of_notMem hnotFiber, mul_zero]
  · have hnotFiber : ω ∉ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} := by
      rw [firstAcceptedFiber_eq restart i]
      exact fun hfiber ↦ hprior hfiber.1
    unfold priorFailureWeight
    rw [Set.indicator_of_notMem hprior, Set.indicator_of_notMem hnotFiber,
      zero_mul]

/-- A success-restricted bound for one attempt
transfers to the corresponding first-acceptance fiber. -/
private lemma firstAcceptedFiberResidual_le
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (bound : ℝ≥0∞)
    (hfixed :
      (∫⁻ ω in restart.successEvent i,
          selectedAttemptResidualSq restart i ω ∂ℙ) ≤
        ℙ (restart.successEvent i) * bound) :
    (∫⁻ ω in {ω | restart.firstAccepted ω = (i : WithTop ℕ)},
        ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint ω)
            (restart.returnedMultiplier ω) ^ 2) ∂ℙ) ≤
      ℙ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} * bound := by
  -- Record measurability once, then factor the prefix weight from each current
  -- coordinate using independence of the strict prefix and singleton attempt.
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
      (∫⁻ ω, priorFailureWeight restart i ω *
          (successResidualObservable restart i ω).2 ∂ℙ) =
        (∫⁻ ω, priorFailureWeight restart i ω ∂ℙ) *
          ∫⁻ ω, (successResidualObservable restart i ω).2 ∂ℙ :=
    ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      hpriorMeas hcurrentMeas.snd
        (hindependent.comp measurable_id measurable_snd)
  have hfactorSuccess :
      (∫⁻ ω, priorFailureWeight restart i ω *
          (successResidualObservable restart i ω).1 ∂ℙ) =
        (∫⁻ ω, priorFailureWeight restart i ω ∂ℙ) *
          ∫⁻ ω, (successResidualObservable restart i ω).1 ∂ℙ :=
    ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      hpriorMeas hcurrentMeas.fst
        (hindependent.comp measurable_id measurable_fst)
  have hcurrentResidualIntegral :
      (∫⁻ ω, (successResidualObservable restart i ω).2 ∂ℙ) =
        ∫⁻ ω in restart.successEvent i,
          selectedAttemptResidualSq restart i ω ∂ℙ := by
    unfold successResidualObservable
    exact lintegral_indicator₀ hsuccessNull _
  have hcurrentSuccessIntegral :
      (∫⁻ ω, (successResidualObservable restart i ω).1 ∂ℙ) =
        ℙ (restart.successEvent i) := by
    unfold successResidualObservable
    exact lintegral_indicator_one₀ hsuccessNull
  -- Factor the fiber probability through the same prefix integral.
  have hmeasureFiber :
      ℙ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} =
        (∫⁻ ω, priorFailureWeight restart i ω ∂ℙ) *
          ℙ (restart.successEvent i) := by
    calc
      ℙ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} =
          ∫⁻ ω, {ω | restart.firstAccepted ω = (i : WithTop ℕ)}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ω ∂ℙ :=
        (lintegral_indicator_one₀ hfiberNull).symm
      _ = ∫⁻ ω, priorFailureWeight restart i ω *
          (successResidualObservable restart i ω).1 ∂ℙ := by
        apply lintegral_congr
        intro ω
        exact (priorFailureWeight_mul_successWeight restart i ω).symm
      _ = (∫⁻ ω, priorFailureWeight restart i ω ∂ℙ) *
          ∫⁻ ω, (successResidualObservable restart i ω).1 ∂ℙ :=
        hfactorSuccess
      _ = (∫⁻ ω, priorFailureWeight restart i ω ∂ℙ) *
          ℙ (restart.successEvent i) := by
        rw [hcurrentSuccessIntegral]
  -- Apply the fixed-attempt numerator estimate between the two factorizations.
  calc
    (∫⁻ ω in {ω | restart.firstAccepted ω = (i : WithTop ℕ)},
        ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint ω)
            (restart.returnedMultiplier ω) ^ 2) ∂ℙ) =
        ∫⁻ ω, {ω | restart.firstAccepted ω = (i : WithTop ℕ)}.indicator
          (fun ω ↦ ENNReal.ofReal
            (KKT.residual f c (restart.returnedPoint ω)
              (restart.returnedMultiplier ω) ^ 2)) ω ∂ℙ :=
      (lintegral_indicator₀ hfiberNull _).symm
    _ = ∫⁻ ω, priorFailureWeight restart i ω *
        (successResidualObservable restart i ω).2 ∂ℙ := by
      apply lintegral_congr
      intro ω
      exact (priorFailureWeight_mul_successResidual restart i ω).symm
    _ = (∫⁻ ω, priorFailureWeight restart i ω ∂ℙ) *
        ∫⁻ ω, (successResidualObservable restart i ω).2 ∂ℙ :=
      hfactorResidual
    _ = (∫⁻ ω, priorFailureWeight restart i ω ∂ℙ) *
        (∫⁻ ω in restart.successEvent i,
          selectedAttemptResidualSq restart i ω ∂ℙ) := by
      rw [hcurrentResidualIntegral]
    _ ≤ (∫⁻ ω, priorFailureWeight restart i ω ∂ℙ) *
        (ℙ (restart.successEvent i) * bound) :=
      mul_le_mul_right hfixed _
    _ = ((∫⁻ ω, priorFailureWeight restart i ω ∂ℙ) *
        ℙ (restart.successEvent i)) * bound :=
      (mul_assoc _ _ _).symm
    _ = ℙ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} * bound := by
      rw [← hmeasureFiber]

/-- Uniform success-restricted attempt bounds pass
through an almost-surely terminating first-success mixture. -/
private lemma residualMeanSquare_le_of_successRestricted
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (hXregion : X ⊆ h.region)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (bound : ℝ≥0∞)
    (htermination : ∀ᵐ ω ∂ℙ, restart.firstAccepted ω ≠ ⊤)
    (hfixed : ∀ i,
      (∫⁻ ω in restart.successEvent i,
          selectedAttemptResidualSq restart i ω ∂ℙ) ≤
        ℙ (restart.successEvent i) * bound) :
    restart.residualMeanSquare ≤ bound := by
  -- Distinct finite values of `firstAccepted` give pairwise disjoint fibers.
  have hdisjoint : Pairwise fun i j : ℕ ↦
      Disjoint {ω | restart.firstAccepted ω = (i : WithTop ℕ)}
        {ω | restart.firstAccepted ω = (j : WithTop ℕ)} := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hi hj
    apply hij
    apply ENat.natCast_inj.mp
    exact hi.symm.trans hj
  have haedisjoint : Pairwise fun i j : ℕ ↦
      AEDisjoint ℙ {ω | restart.firstAccepted ω = (i : WithTop ℕ)}
        {ω | restart.firstAccepted ω = (j : WithTop ℕ)} :=
    hdisjoint.aedisjoint
  have hfiberNull (i : ℕ) :
      NullMeasurableSet {ω | restart.firstAccepted ω = (i : WithTop ℕ)} ℙ :=
    nullMeasurableSetFirstAcceptedFiber hX restart i
  -- Almost-sure termination says that the countable union of finite fibers
  -- has full measure.
  have hunionAE : ∀ᵐ ω ∂ℙ,
      ω ∈ ⋃ i : ℕ, {ω | restart.firstAccepted ω = (i : WithTop ℕ)} := by
    filter_upwards [htermination] with ω hfinite
    obtain ⟨i, hi⟩ : ∃ i : ℕ, restart.firstAccepted ω = (i : WithTop ℕ) := by
      cases hvalue : restart.firstAccepted ω using WithTop.recTopCoe with
      | top => exact False.elim (hfinite hvalue)
      | coe i => exact ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hunionMeasure :
      ℙ (⋃ i : ℕ, {ω | restart.firstAccepted ω = (i : WithTop ℕ)}) = 1 := by
    calc
      ℙ (⋃ i : ℕ, {ω | restart.firstAccepted ω = (i : WithTop ℕ)}) =
          ℙ Set.univ :=
        measure_congr (Filter.eventuallyEqSet_univ.mpr hunionAE)
      _ = 1 := measure_univ
  -- Decompose over the full-measure disjoint union and sum the fiber bounds.
  calc
    restart.residualMeanSquare =
        ∫⁻ ω, ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint ω)
            (restart.returnedMultiplier ω) ^ 2) ∂ℙ := by
      rw [restart.residualMeanSquare_def,
        KKT.Stochastic.residualMeanSquare_def]
    _ = ∫⁻ ω in
          ⋃ i : ℕ, {ω | restart.firstAccepted ω = (i : WithTop ℕ)},
        ENNReal.ofReal
          (KKT.residual f c (restart.returnedPoint ω)
            (restart.returnedMultiplier ω) ^ 2) ∂ℙ := by
      rw [Measure.restrict_eq_self_of_ae_mem hunionAE]
    _ = ∑' i : ℕ,
        ∫⁻ ω in {ω | restart.firstAccepted ω = (i : WithTop ℕ)},
          ENNReal.ofReal
            (KKT.residual f c (restart.returnedPoint ω)
              (restart.returnedMultiplier ω) ^ 2) ∂ℙ :=
      lintegral_iUnion₀ hfiberNull haedisjoint _
    _ ≤ ∑' i : ℕ,
        ℙ {ω | restart.firstAccepted ω = (i : WithTop ℕ)} * bound :=
      ENNReal.tsum_le_tsum fun i ↦
        firstAcceptedFiberResidual_le hX hXregion restart i bound (hfixed i)
    _ = (∑' i : ℕ,
        ℙ {ω | restart.firstAccepted ω = (i : WithTop ℕ)}) * bound :=
      ENNReal.tsum_mul_right
    _ = ℙ (⋃ i : ℕ,
        {ω | restart.firstAccepted ω = (i : WithTop ℕ)}) * bound := by
      rw [measure_iUnion₀ haedisjoint hfiberNull]
    _ = 1 * bound := by rw [hunionMeasure]
    _ = bound := one_mul bound

/-- The returned pair inherits the conditional stochastic
residual bound of a successful attempt. -/
theorem residualMeanSquare_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    restart.residualMeanSquare ≤
      ENNReal.ofReal (StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (Base.initialStepBound h params) (Base.errorStepConstant h params) /
        ((1 - confidence) * ((K : ℝ) - 1))) := by
  -- First establish the global termination fact and the uniform numerator
  -- estimate that will feed the first-success mixture.
  have htermination :=
    terminatesAE K hK confidence confidence_pos confidence_lt_one X hX initial_mem
      restart h_region
  have hfixed (i : ℕ) :=
    successRestrictedSelectedResidual_le K hK confidence confidence_pos
      confidence_lt_one X hX initial_mem restart h_region i
  have hXregion : X ⊆ h.region := fun x hx ↦
    h_region.thickening_subset (Metric.self_subset_cthickening X hx)
  -- Route correction: after isolating the opaque owner normalization in
  -- `firstAccepted_eq_coe_iff`, sum the verified independent fiber bounds.
  exact residualMeanSquare_le_of_successRestricted hX hXregion restart
    (ENNReal.ofReal (StochasticComplexity.complexityConstant
      (LALM.stochasticResidualConstant h params.delta params.beta params.rho
        params.multiplierBound) oracle.noiseLevel
      (Base.initialStepBound h params) (Base.errorStepConstant h params) /
      ((1 - confidence) * ((K : ℝ) - 1)))) htermination hfixed

/-- The primal point selected inside one fixed
restart attempt. -/
private noncomputable def selectedAttemptPoint
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (restart.attempt i).point (restart.outputIndex i ω + 1) ω

/-- The multiplier selected inside one fixed
restart attempt. -/
private noncomputable def selectedAttemptMultiplier
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  (restart.attempt i).multiplier (restart.outputIndex i ω + 1) ω

/-- The selected primal point from a fixed attempt
is almost-everywhere measurable. -/
private lemma aemeasurableSelectedAttemptPoint
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : AEMeasurable (selectedAttemptPoint restart i) ℙ := by
  have hjoint : AEMeasurable
      (fun ω ↦ (restart.outputIndex i ω,
        pointMultiplierObservable restart i ω)) ℙ :=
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

/-- The selected multiplier from a fixed attempt
is almost-everywhere measurable. -/
private lemma aemeasurableSelectedAttemptMultiplier
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : AEMeasurable (selectedAttemptMultiplier restart i) ℙ := by
  have hjoint : AEMeasurable
      (fun ω ↦ (restart.outputIndex i ω,
        pointMultiplierObservable restart i ω)) ℙ :=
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

omit [IsProbabilityMeasure ℙ] in
/-- Almost-everywhere measurable functions on a
countable null-measurable conull partition glue to a global function. -/
private lemma aemeasurable_of_eq_on_countable_partition
    {E : Type*} [MeasurableSpace E]
    (sets : ℕ → Set Ω) (hsets : ∀ i, NullMeasurableSet (sets i) ℙ)
    (hcover : ∀ᵐ ω ∂ℙ, ω ∈ ⋃ i, sets i)
    (selected : ℕ → Ω → E) (returned : Ω → E)
    (hselected : ∀ i, AEMeasurable (selected i) ℙ)
    (heq : ∀ i ω, ω ∈ sets i → returned ω = selected i ω) :
    AEMeasurable returned ℙ := by
  have hrestricted : AEMeasurable returned (ℙ.restrict (⋃ i, sets i)) := by
    rw [aemeasurable_iUnion_iff]
    intro i
    have hselectedRestricted :
        AEMeasurable (selected i) (ℙ.restrict (sets i)) :=
      (hselected i).mono_measure Measure.restrict_le_self
    have heqAE : selected i =ᵐ[ℙ.restrict (sets i)] returned :=
      (ae_restrict_mem₀ (hsets i)).mono fun ω hω ↦
        (heq i ω hω).symm
    exact hselectedRestricted.congr heqAE
  have hmeasure : ℙ.restrict (⋃ i, sets i) = ℙ :=
    Measure.restrict_eq_self_of_ae_mem hcover
  rwa [hmeasure] at hrestricted

/-- Almost-sure termination makes the union of all
finite first-acceptance fibers conull. -/
private lemma firstAcceptedFiberUnion_ae
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (htermination : ∀ᵐ ω ∂ℙ, restart.firstAccepted ω ≠ ⊤) :
    ∀ᵐ ω ∂ℙ,
      ω ∈ ⋃ i : ℕ, {ω | restart.firstAccepted ω = (i : WithTop ℕ)} := by
  filter_upwards [htermination] with ω hfinite
  cases hvalue : restart.firstAccepted ω using WithTop.recTopCoe with
  | top => exact False.elim (hfinite hvalue)
  | coe i => exact Set.mem_iUnion.mpr ⟨i, hvalue⟩

/-- The returned primal point is almost-everywhere
measurable under almost-sure termination. -/
private lemma aemeasurableReturnedPoint
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (htermination : ∀ᵐ ω ∂ℙ, restart.firstAccepted ω ≠ ⊤) :
    AEMeasurable restart.returnedPoint ℙ := by
  let sets : ℕ → Set Ω := fun i ↦
    {ω | restart.firstAccepted ω = (i : WithTop ℕ)}
  have hsets (i : ℕ) : NullMeasurableSet (sets i) ℙ :=
    nullMeasurableSetFirstAcceptedFiber hX restart i
  have hcover : ∀ᵐ ω ∂ℙ, ω ∈ ⋃ i, sets i :=
    firstAcceptedFiberUnion_ae restart htermination
  have heq (i : ℕ) (ω : Ω) (hω : ω ∈ sets i) :
      restart.returnedPoint ω = selectedAttemptPoint restart i ω := by
    have hindex : (restart.firstAccepted ω).untopD 0 = i := by
      rw [hω]
      rfl
    rw [restart.returnedPoint_apply]
    unfold selectedAttemptPoint
    rw [hindex]
  exact aemeasurable_of_eq_on_countable_partition sets hsets hcover
    (selectedAttemptPoint restart) restart.returnedPoint
    (aemeasurableSelectedAttemptPoint restart) heq

/-- The returned multiplier is almost-everywhere
measurable under almost-sure termination. -/
private lemma aemeasurableReturnedMultiplier
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (htermination : ∀ᵐ ω ∂ℙ, restart.firstAccepted ω ≠ ⊤) :
    AEMeasurable restart.returnedMultiplier ℙ := by
  let sets : ℕ → Set Ω := fun i ↦
    {ω | restart.firstAccepted ω = (i : WithTop ℕ)}
  have hsets (i : ℕ) : NullMeasurableSet (sets i) ℙ :=
    nullMeasurableSetFirstAcceptedFiber hX restart i
  have hcover : ∀ᵐ ω ∂ℙ, ω ∈ ⋃ i, sets i :=
    firstAcceptedFiberUnion_ae restart htermination
  have heq (i : ℕ) (ω : Ω) (hω : ω ∈ sets i) :
      restart.returnedMultiplier ω = selectedAttemptMultiplier restart i ω := by
    have hindex : (restart.firstAccepted ω).untopD 0 = i := by
      rw [hω]
      rfl
    rw [restart.returnedMultiplier_apply]
    unfold selectedAttemptMultiplier
    rw [hindex]
  exact aemeasurable_of_eq_on_countable_partition sets hsets hcover
    (selectedAttemptMultiplier restart) restart.returnedMultiplier
    (aemeasurableSelectedAttemptMultiplier restart) heq

/-- The first accepted pair is almost everywhere measurable and
inherits the uniform successful-attempt residual bound. -/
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
        ENNReal.ofReal (StochasticComplexity.complexityConstant
          (LALM.stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          ((1 - confidence) * ((K : ℝ) - 1))) := by
  have htermination :=
    terminatesAE K hK confidence confidence_pos confidence_lt_one X hX initial_mem
      restart h_region
  have hpoint := aemeasurableReturnedPoint hX restart htermination
  have hmultiplier := aemeasurableReturnedMultiplier hX restart htermination
  have hresidual := residualMeanSquare_le K hK confidence confidence_pos
    confidence_lt_one X hX initial_mem restart h_region
  rw [restart.residualMeanSquare_def] at hresidual
  exact ⟨hpoint, hmultiplier, hresidual⟩

/-- At the safeguarded iteration threshold, the returned
pair is stochastic `ε`-KKT. -/
theorem isApproximatePair_of_iterationBound
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X)
    (ε : ℝ≥0) (ε_pos : 0 < ε)
    (h_iterations : StochasticComplexity.complexityConstant
      (LALM.stochasticResidualConstant h params.delta params.beta params.rho
        params.multiplierBound) oracle.noiseLevel
      (Base.initialStepBound h params) (Base.errorStepConstant h params) * ε⁻¹ ^ 2 ≤
      (1 - confidence) * ((K : ℝ) - 1)) :
    KKT.Stochastic.IsApproximatePair ℙ f c ε
      restart.returnedPoint restart.returnedMultiplier := by
  have hreturned := returnedPairResidualBounds K hK confidence confidence_pos
    confidence_lt_one X hX initial_mem restart h_region
  have hε : 0 < (ε : ℝ) := by
    exact_mod_cast ε_pos
  have hεne : (ε : ℝ) ≠ 0 := hε.ne'
  have hKnat : 1 < K := by omega
  have hKreal : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnat
  have hdenominator : 0 < (1 - confidence) * ((K : ℝ) - 1) :=
    mul_pos (sub_pos.mpr confidence_lt_one) (sub_pos.mpr hKreal)
  have hrealRate :
      StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          ((1 - confidence) * ((K : ℝ) - 1)) ≤
        (ε : ℝ) ^ 2 := by
    apply (div_le_iff₀ hdenominator).2
    calc
      StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (Base.initialStepBound h params) (Base.errorStepConstant h params) =
          (StochasticComplexity.complexityConstant
            (LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound) oracle.noiseLevel
            (Base.initialStepBound h params) (Base.errorStepConstant h params) * (ε : ℝ)⁻¹ ^ 2) *
            (ε : ℝ) ^ 2 := by
        field_simp [hεne]
      _ ≤ ((1 - confidence) * ((K : ℝ) - 1)) * (ε : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h_iterations (sq_nonneg (ε : ℝ))
      _ = (ε : ℝ) ^ 2 * ((1 - confidence) * ((K : ℝ) - 1)) := by
        ring
  have hresidual :
      KKT.Stochastic.residualMeanSquare ℙ f c
          restart.returnedPoint restart.returnedMultiplier ≤
        (ε : ℝ≥0∞) ^ 2 := by
    calc
      KKT.Stochastic.residualMeanSquare ℙ f c
          restart.returnedPoint restart.returnedMultiplier ≤
          ENNReal.ofReal (StochasticComplexity.complexityConstant
            (LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound) oracle.noiseLevel
            (Base.initialStepBound h params) (Base.errorStepConstant h params) /
            ((1 - confidence) * ((K : ℝ) - 1))) := hreturned.2.2
      _ ≤ ENNReal.ofReal ((ε : ℝ) ^ 2) :=
        ENNReal.ofReal_le_ofReal hrealRate
      _ = (ε : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.ofReal_pow (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]
  exact KKT.Stochastic.IsApproximatePair.of_residualMeanSquare_le
    hreturned.1 hreturned.2.1 hresidual

end LALM.SafeguardedRestart


end
