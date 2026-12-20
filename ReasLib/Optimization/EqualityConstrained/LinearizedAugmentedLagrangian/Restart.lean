/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticExit
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticSchedule
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.UniformOutput
public import Mathlib.Probability.Process.HittingTime
import ReasLib.MeasureTheory.Integral.Countable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Safeguarded restarts for stochastic LALM

Independent scheduled attempts are accepted when they survive in the
localization set through the horizon. Each attempt has a uniform output
selector independent of its trajectory, and the first accepted attempt
supplies the returned primal point and multiplier.

Under the region condition, the failure bound for one attempt gives a
geometric tail for the number of attempts. The restart terminates almost
surely, and its expected attempt count is at most
`1 / (1 - confidence)` for a confidence parameter strictly between zero and one.
-/

public section

open MeasureTheory
open LALM.StochasticRun.UniformOutput
open scoped BigOperators ENNReal NNReal

namespace LALM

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

/-- A full-tail coupling of independent scheduled attempts and uniform output selectors.
Each attempt supplies a complete trajectory, while executed work stops at its
first localization exit. -/
structure SafeguardedRestart
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (params : LALM.Parameters h x₀ multiplier₀)
    (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The complete stochastic NR-LALM witness attached to each restart attempt.
  Values after a localization exit are retained by this coupling structure and
  must not be read as additional executed oracle calls. -/
  attempt (i : ℕ) : _root_.LALM.StochasticRun.ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K
  /-- The independent uniform selector used to return an iterate from each attempt. -/
  outputIndex (i : ℕ) (ω : Ω) : ℕ
  /-- Every selector is uniform on the indices `1, …, K - 1`. -/
  outputIndex_hasLaw (i : ℕ) :
    ProbabilityTheory.HasLaw (outputIndex i) (indexLaw K hK).toMeasure ℙ
  /-- Within an attempt, the selector is independent of the complete trajectory. -/
  outputIndex_indep_attempt (i : ℕ) :
    ProbabilityTheory.IndepFun (outputIndex i)
      (fun ω ↦
        (fun k j ↦ (attempt i).sample k j ω,
          fun k ↦ (attempt i).point k ω,
          fun k ↦ (attempt i).multiplier k ω,
          fun k ↦ (attempt i).step k ω)) ℙ
  /-- Complete attempt observables, including their selectors, are mutually independent. -/
  independent_attempt : ProbabilityTheory.iIndepFun
    (fun i ω ↦
      (outputIndex i ω,
        fun k j ↦ (attempt i).sample k j ω,
        fun k ↦ (attempt i).point k ω,
        fun k ↦ (attempt i).multiplier k ω,
        fun k ↦ (attempt i).step k ω)) ℙ

namespace SafeguardedRestart

variable {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}

/-- Classical membership decisions reflect
membership in the safeguard set. -/
private lemma classicalMembershipDecision_eq_true
    (x : EuclideanSpace ℝ (Fin n)) :
    @decide (x ∈ X) (Classical.propDecidable _) = true ↔ x ∈ X := by
  simp only [decide_eq_true_eq]

/-- The classical logical indicator that the full-tail witness survives all
`K` safeguard membership tests.  It is a prefix mask and does not provide an
executable membership oracle or claim that the witness tail was evaluated. -/
noncomputable def completionIndicator
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : Bool :=
  (List.range K).all (fun k ↦
    @decide ((restart.attempt i).point (k + 1) ω ∈ X)
      (Classical.propDecidable _))

/-- An attempt completes exactly when all one-based iterates pass the safeguard. -/
theorem completionIndicator_eq_true
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    restart.completionIndicator i ω = true ↔
      ∀ j ∈ Finset.Icc 1 K, (restart.attempt i).point j ω ∈ X := by
  -- Reindex the zero-based Boolean list by the one-based iteration interval.
  simp only [completionIndicator, List.all_eq_true, List.mem_range]
  constructor
  · intro hall j hj
    have hjBounds := Finset.mem_Icc.mp hj
    have hkBound : j - 1 < K := by omega
    have hindex : j - 1 + 1 = j := Nat.sub_add_cancel hjBounds.1
    have hpoint : (restart.attempt i).point (j - 1 + 1) ω ∈ X := by
      exact (classicalMembershipDecision_eq_true
        ((restart.attempt i).point (j - 1 + 1) ω)).mp (hall (j - 1) hkBound)
    simpa only [hindex] using hpoint
  · intro hall k hk
    have hmem : k + 1 ∈ Finset.Icc 1 K := by
      simp only [Finset.mem_Icc]
      omega
    exact (classicalMembershipDecision_eq_true
      ((restart.attempt i).point (k + 1) ω)).mpr (hall (k + 1) hmem)

/-- The event that attempt `i` completes all safeguarded iterations. -/
def successEvent
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) : Set Ω :=
  {ω | restart.completionIndicator i ω = true}

/-- The restart success event is the localization survival event of its run. -/
theorem successEvent_eq_survivalEvent
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    restart.successEvent i = survivalEvent (restart.attempt i) X K := by
  -- Both events require the same one-based finite point prefix.
  ext ω
  simp only [successEvent, Set.mem_ofPred_eq, completionIndicator_eq_true,
    mem_survivalEvent, Finset.mem_Icc, Set.mem_Icc]

/-- The coupled success event is exactly the event
that the full-tail witness's first localization exit occurs strictly after the
charged horizon. -/
theorem successEvent_eq_firstExitSurvival
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    restart.successEvent i =
      {ω | (K : WithTop ℕ) <
        StochasticRun.Localization.exitTime (restart.attempt i) X ω} := by
  rw [restart.successEvent_eq_survivalEvent]
  ext ω
  rw [StochasticRun.Localization.mem_survivalEvent]
  simp only [Set.mem_ofPred_eq, ← not_le,
    StochasticRun.Localization.exitTime_le_iff]
  simp

/-- Pointwise form of the first-exit interpretation
of the coupled success event. -/
theorem mem_successEvent_iff_firstExit
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    ω ∈ restart.successEvent i ↔
      (K : WithTop ℕ) <
        StochasticRun.Localization.exitTime (restart.attempt i) X ω := by
  rw [restart.successEvent_eq_firstExitSurvival]
  simp only [Set.mem_ofPred_eq]

/-- The zero-based index of the first successful attempt, or `⊤`. -/
noncomputable def firstAccepted
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X) :
    Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter restart.completionIndicator {true} 0

/-- The first accepted index is `⊤` exactly when every attempt fails. -/
theorem firstAccepted_eq_top_iff
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.firstAccepted ω = ⊤ ↔ ∀ i, ω ∉ restart.successEvent i := by
  -- Apply the hitting-time characterization without crossing the `ENat` wrapper.
  rw [firstAccepted, MeasureTheory.hittingAfter_eq_top_iff]
  simp only [Nat.zero_le, true_imp_iff, successEvent, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]

/-- A finite first accepted index belongs to its success event. -/
theorem firstAccepted_mem_successEvent
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) (htermination : restart.firstAccepted ω ≠ ⊤) :
    ω ∈ restart.successEvent ((restart.firstAccepted ω).untop htermination) := by
  -- The finite hitting time belongs to the target singleton.
  have hmem : restart.completionIndicator
      (restart.firstAccepted ω).untopA ω ∈ ({true} : Set Bool) := by
    simpa only [firstAccepted] using
      (MeasureTheory.hittingAfter_mem_set_of_ne_top
        (u := restart.completionIndicator) (s := ({true} : Set Bool))
        (n := 0) (ω := ω) htermination)
  have hindex : (restart.firstAccepted ω).untopA =
      (restart.firstAccepted ω).untop htermination := by
    exact WithTop.untopA_eq_untop htermination
  rw [hindex] at hmem
  simpa only [successEvent, Set.mem_ofPred_eq, Set.mem_singleton_iff] using hmem

/-- A finite first accepted index is characterized
by success there and failure at every earlier index. -/
theorem firstAccepted_eq_coe_iff
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    restart.firstAccepted ω = (i : WithTop ℕ) ↔
      ω ∈ restart.successEvent i ∧ ∀ j < i, ω ∉ restart.successEvent j := by
  -- Use hitting-time minimality in both directions.
  constructor
  · intro hfirst
    have htermination : restart.firstAccepted ω ≠ ⊤ := by
      rw [hfirst]
      exact WithTop.coe_ne_top
    constructor
    · have hsuccess := restart.firstAccepted_mem_successEvent ω htermination
      have hindex : (restart.firstAccepted ω).untop htermination = i := by
        apply WithTop.coe_injective
        calc
          ((restart.firstAccepted ω).untop htermination : WithTop ℕ) =
              restart.firstAccepted ω := WithTop.coe_untop _ _
          _ = (i : WithTop ℕ) := hfirst
      rwa [hindex] at hsuccess
    · intro j hji
      have hjlt : (j : WithTop ℕ) < restart.firstAccepted ω := by
        rw [hfirst]
        exact_mod_cast hji
      have hjltHitting : (j : WithTop ℕ) < MeasureTheory.hittingAfter
          restart.completionIndicator ({true} : Set Bool) 0 ω := hjlt
      have hnotMem := MeasureTheory.notMem_of_lt_hittingAfter
        (u := restart.completionIndicator) (s := ({true} : Set Bool))
        (n := 0) (k := j) (ω := ω) hjltHitting (Nat.zero_le j)
      simpa only [successEvent, Set.mem_ofPred_eq, Set.mem_singleton_iff] using hnotMem
  · rintro ⟨hiSuccess, hprior⟩
    have hiMem : restart.completionIndicator i ω ∈ ({true} : Set Bool) := by
      simpa only [successEvent, Set.mem_ofPred_eq, Set.mem_singleton_iff] using hiSuccess
    have hleHitting :=
      MeasureTheory.hittingAfter_le_of_mem (u := restart.completionIndicator)
        (s := ({true} : Set Bool)) (n := 0) (ω := ω) (Nat.zero_le i) hiMem
    have hle : restart.firstAccepted ω ≤ (i : WithTop ℕ) := hleHitting
    have hge : (i : WithTop ℕ) ≤ restart.firstAccepted ω := by
      apply le_of_not_gt
      intro hlt
      have htermination : restart.firstAccepted ω ≠ ⊤ :=
        ne_top_of_lt (hlt.trans (WithTop.coe_lt_top i))
      have hjlt : (restart.firstAccepted ω).untop htermination < i := by
        exact (WithTop.untop_lt_iff htermination).mpr hlt
      apply hprior ((restart.firstAccepted ω).untop htermination) hjlt
      exact restart.firstAccepted_mem_successEvent ω htermination
    exact le_antisymm hle hge

/-- The one-based number of attempted runs, represented as an extended natural. -/
noncomputable def attemptCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  (restart.firstAccepted ω).recTopCoe ⊤ (fun i ↦ (i + 1 : ℕ))

/-- The attempt count is infinite exactly when no attempt succeeds. -/
theorem attemptCount_eq_top_iff
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.attemptCount ω = ⊤ ↔ restart.firstAccepted ω = ⊤ := by
  -- Eliminate the finite-or-infinite first-acceptance index.
  cases hfirst : restart.firstAccepted ω using WithTop.recTopCoe with
  | top => simp only [attemptCount, hfirst, WithTop.recTopCoe_top]
  | coe i =>
      simp only [attemptCount, hfirst, WithTop.recTopCoe_coe,
        ENat.natCast_ne_top, WithTop.coe_ne_top]

/-- The returned primal point selected from the first successful attempt. -/
noncomputable def returnedPoint
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  let i := (restart.firstAccepted ω).untopD 0
  (restart.attempt i).point (restart.outputIndex i ω + 1) ω

/-- The returned point has its explicit first-accepted-index formula. -/
theorem returnedPoint_apply
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.returnedPoint ω =
      (restart.attempt ((restart.firstAccepted ω).untopD 0)).point
        (restart.outputIndex ((restart.firstAccepted ω).untopD 0) ω + 1) ω := by
  rfl

/-- The returned multiplier selected from the first successful attempt. -/
noncomputable def returnedMultiplier
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  let i := (restart.firstAccepted ω).untopD 0
  (restart.attempt i).multiplier (restart.outputIndex i ω + 1) ω

/-- The returned multiplier has its explicit first-accepted-index formula. -/
theorem returnedMultiplier_apply
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.returnedMultiplier ω =
      (restart.attempt ((restart.firstAccepted ω).untopD 0)).multiplier
        (restart.outputIndex ((restart.firstAccepted ω).untopD 0) ω + 1) ω := by
  rfl

/-- The expected squared KKT residual of the pair returned by the wrapper. -/
noncomputable def residualMeanSquare
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X) : ℝ≥0∞ :=
  KKT.Stochastic.residualMeanSquare ℙ f c restart.returnedPoint restart.returnedMultiplier

/-- The restart residual is the canonical stochastic KKT residual. -/
theorem residualMeanSquare_def
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X) :
    restart.residualMeanSquare =
      KKT.Stochastic.residualMeanSquare ℙ f c
        restart.returnedPoint restart.returnedMultiplier := by
  rfl

/-- The complete observable type stored for one attempt. -/
private abbrev AttemptObservable (Ξ : Type u) (n m : ℕ) :=
  ℕ × ((ℕ → ℕ → Ξ) ×
    (ℕ → EuclideanSpace ℝ (Fin n)) ×
    (ℕ → EuclideanSpace ℝ (Fin m)) ×
    (ℕ → EuclideanSpace ℝ (Fin n)))

/-- Records whose point trajectory fails a safeguard test. -/
private def attemptFailureRecords
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (AttemptObservable Ξ n m) :=
  {z | ∀ j ∈ Finset.Icc 1 K, z.2.2.1 j ∈ X}ᶜ

/-- The record-level failure event is measurable. -/
private lemma measurableSet_attemptFailureRecords
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) :
    MeasurableSet (attemptFailureRecords (Ξ := Ξ) (m := m) K X) := by
  -- Build the finite success event coordinatewise, then take its complement.
  have hcoordinate (j : ℕ) : MeasurableSet
      {z : AttemptObservable Ξ n m | z.2.2.1 j ∈ X} :=
    hX.preimage (measurable_pi_apply j |>.comp measurable_snd.snd.fst)
  have hsuccess : MeasurableSet
      {z : AttemptObservable Ξ n m | ∀ j ∈ Finset.Icc 1 K, z.2.2.1 j ∈ X} := by
    induction Finset.Icc 1 K using Finset.induction with
    | empty =>
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
          Set.ofPred_true, MeasurableSet.univ]
    | insert a s ha hs =>
        simpa only [Finset.forall_mem_insert, Set.ofPred_and] using
          (hcoordinate a).inter hs
  exact hsuccess.compl

/-- Pulling back record failure gives attempt failure. -/
private lemma attemptFailureRecords_preimage
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    (fun ω ↦
      (restart.outputIndex i ω,
        fun k j ↦ (restart.attempt i).sample k j ω,
        fun k ↦ (restart.attempt i).point k ω,
        fun k ↦ (restart.attempt i).multiplier k ω,
        fun k ↦ (restart.attempt i).step k ω)) ⁻¹'
        attemptFailureRecords (Ξ := Ξ) (m := m) K X =
      (restart.successEvent i)ᶜ := by
  -- The record condition is exactly the negation of the completion theorem.
  ext ω
  simp only [Set.mem_preimage, attemptFailureRecords, Set.mem_compl_iff,
    Set.mem_ofPred_eq, successEvent, completionIndicator_eq_true]

/-- The attempt-count tail is the intersection of
the first `t` failure events. -/
private lemma attemptCount_tail_eq_failureInter
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (t : ℕ) :
    {ω | t < restart.attemptCount ω} =
      ⋂ i ∈ Finset.range t, (restart.successEvent i)ᶜ := by
  -- Split on the finite first-success index and compare it with `t`.
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
    Set.mem_compl_iff]
  cases hfirst : restart.firstAccepted ω using WithTop.recTopCoe with
  | top =>
      have hall := (restart.firstAccepted_eq_top_iff ω).mp hfirst
      simp only [attemptCount, hfirst, WithTop.recTopCoe_top, ENat.natCast_lt_top,
        true_iff]
      exact fun i _hi ↦ hall i
  | coe a =>
      have hcharacterization :=
        (restart.firstAccepted_eq_coe_iff a ω).mp hfirst
      simp only [attemptCount, hfirst, WithTop.recTopCoe_coe, ENat.natCast_lt_natCast]
      constructor
      · intro ht i hit
        apply hcharacterization.2 i
        omega
      · intro hall
        have hta : t ≤ a := by
          by_contra hnot
          have hat : a < t := Nat.lt_of_not_ge hnot
          exact hall a hat hcharacterization.1
        omega

/-- The attempt-count tail is dominated by independent failure probabilities. -/
theorem attemptCount_tail_le
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (t : ℕ) :
    ℙ {ω | t < restart.attemptCount ω} ≤ ENNReal.ofReal confidence ^ t := by
  -- Each attempt fails with probability at most `confidence`.
  have hfailure (i : ℕ) :
      ℙ (restart.successEvent i)ᶜ ≤ ENNReal.ofReal confidence := by
    have hsuccessNull : NullMeasurableSet (restart.successEvent i) ℙ := by
      rw [restart.successEvent_eq_survivalEvent]
      exact nullMeasurableSet_survivalEvent (restart.attempt i) X hX K
    have hsuccessLower : ENNReal.ofReal (1 - confidence) ≤
        ℙ (restart.successEvent i) := by
      rw [restart.successEvent_eq_survivalEvent]
      exact survivalProbability_ge K hK confidence confidence_pos X hX initial_mem
        (restart.attempt i) h_region
    have hconfidence : ENNReal.ofReal confidence ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal confidence_lt_one.le
    calc
      ℙ (restart.successEvent i)ᶜ = 1 - ℙ (restart.successEvent i) :=
        prob_compl_eq_one_sub₀ hsuccessNull
      _ ≤ 1 - ENNReal.ofReal (1 - confidence) :=
        tsub_le_tsub_left hsuccessLower 1
      _ = ENNReal.ofReal confidence := by
        rw [ENNReal.ofReal_sub 1 confidence_pos.le, ENNReal.ofReal_one,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top hconfidence]
  -- Mutual independence factors the finite intersection of failures.
  have hfactor := restart.independent_attempt.measure_inter_preimage_eq_mul
    (Finset.range t)
    (sets := fun _ ↦ attemptFailureRecords (Ξ := Ξ) (m := m) K X)
    (fun _ _ ↦ measurableSet_attemptFailureRecords K X hX)
  rw [restart.attemptCount_tail_eq_failureInter t]
  calc
    ℙ (⋂ i ∈ Finset.range t, (restart.successEvent i)ᶜ) =
        ∏ i ∈ Finset.range t, ℙ (restart.successEvent i)ᶜ := by
      simpa only [attemptFailureRecords_preimage] using hfactor
    _ ≤ ∏ _i ∈ Finset.range t, ENNReal.ofReal confidence :=
      Finset.prod_le_prod fun i _hi ↦ hfailure i
    _ = ENNReal.ofReal confidence ^ t := by simp

/-- Independent safeguarded restarts terminate almost surely. -/
theorem terminatesAE
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∀ᵐ ω ∂ℙ, restart.firstAccepted ω ≠ ⊤ := by
  -- The nontermination event lies in every geometric attempt-count tail.
  rw [ae_iff]
  simp only [not_ne_iff]
  refine ENNReal.eq_zero_of_le_mul_pow (ε := 1)
    (ENNReal.ofReal_lt_one.mpr confidence_lt_one) ?_
  intro t
  calc
    ℙ {ω | restart.firstAccepted ω = ⊤} ≤
        ℙ {ω | t < restart.attemptCount ω} := by
      apply measure_mono
      intro ω hω
      have hcount : restart.attemptCount ω = ⊤ :=
        (restart.attemptCount_eq_top_iff ω).2 hω
      simp only [Set.mem_ofPred_eq, hcount, ENat.natCast_lt_top]
    _ ≤ ENNReal.ofReal confidence ^ t :=
      restart.attemptCount_tail_le confidence confidence_pos confidence_lt_one
        hX initial_mem h_region t
    _ = (1 : ℝ≥0) * ENNReal.ofReal confidence ^ t := by simp

/-- The expected number of attempts is at most
`1 / (1 - confidence)`. -/
theorem expectedAttemptCount_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∫⁻ ω, (restart.attemptCount ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (1 / (1 - confidence)) := by
  -- Sum the geometric tail bound and normalize its closed form in `ℝ≥0∞`.
  calc
    (∫⁻ ω, (restart.attemptCount ω : ℝ≥0∞) ∂ℙ) ≤
        ∑' t : ℕ, ℙ {ω | t < restart.attemptCount ω} :=
      MeasureTheory.lintegral_enat_le_tsum_measure_lt restart.attemptCount
    _ ≤
        ∑' t : ℕ, ENNReal.ofReal confidence ^ t :=
      ENNReal.tsum_le_tsum fun t ↦
        restart.attemptCount_tail_le confidence confidence_pos confidence_lt_one
          hX initial_mem h_region t
    _ = (1 - ENNReal.ofReal confidence)⁻¹ := ENNReal.tsum_geometric _
    _ = ENNReal.ofReal (1 / (1 - confidence)) := by
      rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr confidence_lt_one),
        ENNReal.ofReal_one, ENNReal.ofReal_sub 1 confidence_pos.le,
        ENNReal.ofReal_one, one_div]

end SafeguardedRestart

end LALM

end
