/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Probability.Process.HittingTime
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticConstants
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticRun
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Localization
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticPrefixBounds
import ReasLib.Probability.Process.Survival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Localization and exit times for stochastic correction runs

The localization set uses objective and feasibility thresholds, with an objective
allowance inversely proportional to the confidence parameter. A region condition
places a closed neighborhood of the localization set inside the regularity region
so that bounded base steps have admissible base and correction segments.

The exit time is the first positive index outside the set. Survival through a
horizon gives admissibility and a radius bound for the next transition, as well
as a multiplier bound at its successor. The multiplier update also gives a
feasibility bound at that successor.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

namespace StochasticRun

variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀} {Q B b : ℕ+}

namespace Localization

/-- The corrected confidence-dependent stochastic objective threshold. -/
@[expose] noncomputable def objectiveBound (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (confidence : ℝ) : ℝ :=
  LALM.Localization.stochasticObjectiveBound (deterministicObjectiveBound h params)
    (lyapunovErrorConstant h params) (errorAverageConstant h oracle params) confidence

/-- The corrected stochastic objective threshold has its explicit formula. -/
theorem objectiveBound_def (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (confidence : ℝ) :
    objectiveBound h oracle params confidence = deterministicObjectiveBound h params +
      2 * lyapunovErrorConstant h params * errorAverageConstant h oracle params /
        confidence := by
  -- Expose the deterministic threshold and stochastic confidence correction.
  rfl

/-- The corrected confidence-dependent stochastic objective--feasibility
localization set. -/
@[expose] def sublevel (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (confidence : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  LALM.Localization.sublevel f c (objectiveBound h oracle params confidence)
    params.rho params.multiplierBound

/-- Membership in the corrected stochastic localization set is the conjunction
of its objective and feasibility inequalities. -/
theorem mem_sublevel (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (confidence : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ sublevel h oracle params confidence ↔
      f x ≤ objectiveBound h oracle params confidence ∧
        ‖c x‖ ≤ 2 * params.multiplierBound / params.rho := by
  rfl

/-- The two geometric conditions on a corrected stochastic localization set. -/
@[expose] def RegionCondition (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  LALM.Localization.BufferedRegion (sublevel h oracle params confidence) X h.region
    (localizationRadius h params)

/-- The corrected stochastic region condition is objective--feasibility
localization-set containment together with containment of the closed corrected
localization neighborhood. -/
theorem regionCondition_iff (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    RegionCondition h oracle params confidence X ↔
      sublevel h oracle params confidence ⊆ X ∧
        Metric.cthickening (localizationRadius h params) X ⊆ h.region := Iff.rfl

/-- Construct the corrected stochastic region condition from its two geometric clauses. -/
theorem RegionCondition.of
    {confidence : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (h_sublevel : sublevel h oracle params confidence ⊆ X)
    (h_thickening : Metric.cthickening (localizationRadius h params) X ⊆ h.region) :
    RegionCondition h oracle params confidence X :=
  ⟨h_sublevel, h_thickening⟩

/-- A corrected stochastic localization region contains its objective--feasibility
localization set. -/
theorem RegionCondition.sublevel_subset
    {confidence : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (h_region : RegionCondition h oracle params confidence X) :
    sublevel h oracle params confidence ⊆ X := h_region.1

/-- The corrected localization neighborhood lies in the regularity region. -/
theorem RegionCondition.thickening_subset
    {confidence : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (h_region : RegionCondition h oracle params confidence X) :
    Metric.cthickening (localizationRadius h params) X ⊆ h.region := h_region.2

/-- Under the corrected stochastic region condition, a base step of norm at most
`params.delta` from a point of `X` keeps both update segments in the regularity region. -/
theorem RegionCondition.isAdmissible_of_mem_of_norm_le
    {confidence : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (h_region : RegionCondition h oracle params confidence X)
    (x p : EuclideanSpace ℝ (Fin n)) (hx : x ∈ X)
    (hp : ‖p‖ ≤ params.delta) :
    IsAdmissible h x p := by
  refine isAdmissible_of_cthickening_subset h params.delta X x p ?_ hx hp
  simpa only [localizationRadius_def] using h_region.thickening_subset

/-- The first time at or after iteration `1` when a corrected stochastic run
leaves a localization set. -/
@[expose] noncomputable def exitTime
    {P : Measure Ω} [IsProbabilityMeasure P]
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) : Ω → ℕ∞ :=
  MeasureTheory.hittingAfter run.point Xᶜ 1

/-- The corrected localization exit time is the hitting time of the complement. -/
theorem exitTime_def
    {P : Measure Ω} [IsProbabilityMeasure P]
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    exitTime run X = MeasureTheory.hittingAfter run.point Xᶜ 1 := by
  rfl

/-- Exiting by `K` means that a corrected iterate leaves the localization set
at an index from `1` through `K`. -/
theorem exitTime_le_iff
    {P : Measure Ω} [IsProbabilityMeasure P]
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (ω : Ω) (K : ℕ) :
    exitTime run X ω ≤ K ↔
      ∃ j ∈ Set.Icc 1 K, run.point j ω ∉ X := by
  -- Apply the canonical finite-horizon characterization of a hitting time.
  rw [exitTime_def]
  constructor
  · intro h_exit
    obtain ⟨j, hj, hpoint⟩ :=
      (MeasureTheory.hittingAfter_le_iff
        (u := run.point) (s := Xᶜ) (n := 1) (i := K) (ω := ω)).mp h_exit
    exact ⟨j, hj, hpoint⟩
  · rintro ⟨j, hj, hpoint⟩
    exact (MeasureTheory.hittingAfter_le_iff
      (u := run.point) (s := Xᶜ) (n := 1) (i := K) (ω := ω)).mpr
        ⟨j, hj, hpoint⟩

/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

variable {confidence : ℝ}

/-- The event that a corrected stochastic run stays in `X` at each index from `1` through `K`. -/
@[expose] def survivalEvent
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) : Set Ω :=
  ProbabilityTheory.survivalEvent run.point X 1 K

/-- Survival membership is the corresponding strict
comparison with the corrected localization exit time. -/
theorem mem_survivalEvent_iff_lt_exitTime
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (ω : Ω) :
    ω ∈ survivalEvent run X K ↔ (K : ℕ∞) < exitTime run X ω := by
  -- Expose the owner definition without unfolding it in analytic consumers.
  rfl

/-- Survival through `K` is membership in the
localization set at every one-based index through `K`. -/
theorem mem_survivalEvent
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (ω : Ω) :
    ω ∈ survivalEvent run X K ↔
      ∀ j ∈ Set.Icc 1 K, run.point j ω ∈ X :=
  ProbabilityTheory.mem_survivalEvent run.point X 1 K ω

/-- Survival at a successor horizon is survival at
the preceding horizon together with localization of the new corrected point. -/
theorem mem_survivalEvent_succ_iff
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (omega : Ω) :
    omega ∈ survivalEvent run X (k + 1) ↔
      omega ∈ survivalEvent run X k ∧ run.point (k + 1) omega ∈ X := by
  -- Split the finite one-based interval at its last index.
  rw [mem_survivalEvent, mem_survivalEvent]
  constructor
  · intro hsurvival
    constructor
    · intro j hj
      exact hsurvival j ⟨hj.1, Nat.le.step hj.2⟩
    · exact hsurvival (k + 1) ⟨Nat.succ_pos k, le_rfl⟩
  · rintro ⟨hprevious, hlast⟩ j hj
    rcases hj with ⟨hjOne, hjTop⟩
    by_cases hjPrevious : j ≤ k
    · exact hprevious j ⟨hjOne, hjPrevious⟩
    · have hjLast : j = k + 1 := by omega
      simpa only [hjLast] using hlast

/-- Survival through horizon zero is automatic. -/
theorem mem_survivalEvent_zero
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (omega : Ω) :
    omega ∈ survivalEvent run X 0 := by
  -- The defining one-based interval through zero is empty.
  rw [mem_survivalEvent]
  intro j hj
  rcases hj with ⟨hjOne, hjZero⟩
  omega

/-- A surviving run lies in the localization set at
its current horizon, including the initialized zero horizon. -/
theorem currentPoint_mem_of_survival
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (k : ℕ) (omega : Ω) (homega : omega ∈ survivalEvent run X k) :
    run.point k omega ∈ X := by
  -- At positive horizons this is the final point in the survival interval.
  cases k with
  | zero => simpa only [run.point_zero] using initial_mem
  | succ k =>
      exact (mem_survivalEvent run X (k + 1) omega).mp homega (k + 1)
        ⟨Nat.succ_pos k, le_rfl⟩

/-- If the corrected points with index below `N` lie in `X` and `X` satisfies the region
condition, those transitions are admissible with base-step norm at most `params.delta`,
and the multipliers through `N` have norm at most `params.multiplierBound`. -/
theorem prefixBounds_of_points_mem
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (N : ℕ)
    (hpoints : ∀ j < N, run.point j ω ∈ X) :
    (∀ j < N, IsAdmissible h (run.point j ω) (run.baseStep j ω)) ∧
      (∀ j < N, ‖run.baseStep j ω‖ ≤ params.delta) ∧
      (∀ j ≤ N, ‖run.multiplier j ω‖ ≤ params.multiplierBound) := by
  -- Carry all three mutually dependent bounds in one induction.
  induction N with
  | zero =>
      constructor
      · intro j hj
        omega
      · constructor
        · intro j hj
          omega
        · intro j hj
          have hjZero : j = 0 := by omega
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
        h_region.thickening_subset
          (Metric.self_subset_cthickening X hpointX)
      have heffective := run.normEffectiveMultiplier_le N ω hprev.2.2
      have hstep :=
        run.normBaseStep_le_of_normEffectiveMultiplier_le N ω hpointRegion heffective
      have hadmissible :=
        h_region.isAdmissible_of_mem_of_norm_le
          (run.point N ω) (run.baseStep N ω) hpointX hstep
      have hnewMultiplier :=
        run.normMultiplier_succ_le_of_normBaseStep_le N ω hadmissible hstep
      constructor
      · intro j hj
        by_cases hjOld : j < N
        · exact hprev.1 j hjOld
        · have hjEq : j = N := by omega
          simpa only [hjEq] using hadmissible
      · constructor
        · intro j hj
          by_cases hjOld : j < N
          · exact hprev.2.1 j hjOld
          · have hjEq : j = N := by omega
            simpa only [hjEq] using hstep
        · intro j hj
          by_cases hjOld : j ≤ N
          · exact hprev.2.2 j hjOld
          · have hjEq : j = N + 1 := by omega
            simpa only [hjEq] using hnewMultiplier

/-- For a corrected run initialized in `X` satisfying the region condition, survival
through `k` gives admissibility and the base-step radius bound through transition `k`,
and the multiplier norm bound through iteration `k + 1`. -/
theorem preExitPrefixBounds
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (k : ℕ) (hω : ω ∈ survivalEvent run X k) :
    (∀ j < k + 1, IsAdmissible h (run.point j ω) (run.baseStep j ω)) ∧
      (∀ j < k + 1, ‖run.baseStep j ω‖ ≤ params.delta) ∧
      (∀ j ≤ k + 1, ‖run.multiplier j ω‖ ≤ params.multiplierBound) := by
  -- Add the initial point to the one-based membership facts from survival.
  apply prefixBounds_of_points_mem run X h_region ω (k + 1)
  intro j hj
  by_cases hjZero : j = 0
  · subst j
    simpa only [run.point_zero] using initial_mem
  · exact (mem_survivalEvent run X k ω).mp hω j
      ⟨Nat.one_le_iff_ne_zero.mpr hjZero, by omega⟩

/-- Initialization in `X`, the region condition, and survival through `k` imply
admissibility of the corrected transition at `k`. -/
theorem preExitAdmissible
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (k : ℕ) (hω : ω ∈ survivalEvent run X k) :
    IsAdmissible h (run.point k ω) (run.baseStep k ω) :=
  (preExitPrefixBounds run X initial_mem h_region ω k hω).1 k
    (Nat.lt_succ_self k)

/-- Initialization in `X`, the region condition, and survival through `k` bound the
corrected base-step norm at `k` by `params.delta`. -/
theorem preExitBaseStepNorm_le
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (k : ℕ) (hω : ω ∈ survivalEvent run X k) :
    ‖run.baseStep k ω‖ ≤ params.delta :=
  (preExitPrefixBounds run X initial_mem h_region ω k hω).2.1 k
    (Nat.lt_succ_self k)

/-- For a run initialized in `X` satisfying the region condition, survival through
`k - 1` bounds the constraint norm at the positive index `k` by twice the
multiplier norm bound divided by the penalty. -/
theorem constraintNorm_le_of_survival
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (k : ℕ) (hk : 1 ≤ k)
    (hω : ω ∈ survivalEvent run X (k - 1)) :
    ‖c (run.point k ω)‖ ≤ 2 * params.multiplierBound / params.rho := by
  obtain ⟨j, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hsurvival : ω ∈ survivalEvent run X j := by
    simpa using hω
  have hbounds := preExitPrefixBounds run X initial_mem h_region ω j hsurvival
  have hprevious := hbounds.2.2 j (by omega)
  have hcurrent := hbounds.2.2 (j + 1) (by omega)
  have hresidualIdentity :
      (params.rho : ℝ) • c (run.point (j + 1) ω) =
        run.multiplier (j + 1) ω - run.multiplier j ω := by
    have hupdate :
        run.multiplier (j + 1) ω = run.multiplier j ω +
          (params.rho : ℝ) • c (run.point (j + 1) ω) :=
      by
        rw [run.multiplier_succ, nextMultiplier_def, ← run.point_succ]
    rw [hupdate]
    module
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

/-- Corrected survival events decrease with the
horizon. -/
theorem survivalEvent_antitone
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) {j k : ℕ} (hjk : j ≤ k) :
    survivalEvent run X k ⊆ survivalEvent run X j :=
  ProbabilityTheory.survivalEvent_antitone run.point X 1 hjk

/-- A measurable localization set gives a
null-measurable corrected survival event. -/
theorem nullMeasurableSet_survivalEvent
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) (K : ℕ) :
    NullMeasurableSet (survivalEvent run X K) P :=
  ProbabilityTheory.nullMeasurableSet_survivalEvent run.point X hX 1 K
    (fun j _ ↦ run.aemeasurable_point j)

end Localization

end StochasticRun

end LALM.Correction

end
