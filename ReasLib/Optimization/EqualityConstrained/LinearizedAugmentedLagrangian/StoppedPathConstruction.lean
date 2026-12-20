/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedLyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedEstimatorMoments
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedExit
import Mathlib.Tactic.Linarith

/-!
# Construction of finite stopped paths

The prefix invariant of a stopped attempt supplies its SPIDER moment recursion
and certifies the Lyapunov descent, the initial potential bound, and the
terminal lower bound on the actual active prefix. For a positive horizon
these data construct a stopped path with the canonical step budget and
error coefficient.

Telescoping the Lyapunov inequalities bounds the objective at the first exit
in terms of accumulated clipped estimator error. This yields an exit control
whose threshold is the scheduled error bound divided by the positive
confidence parameter.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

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

open LALM.FiniteStopped

variable {attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X}

/-- The canonical finite stopped attempt satisfies the actual
refresh/update SPIDER moment recursion without an additional probabilistic
certificate. -/
theorem canonicalFiniteStoppedSPIDERRecursion
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    FiniteStoppedSPIDERRecursion attempt :=
  FiniteStoppedSPIDERRecursion.ofPrefixInvariant attempt
    (finiteStoppedPrefixInvariant attempt)

/-- The canonical finite stopped attempt has the pathwise and
probabilistic components of the stopped energy coupling. -/
theorem canonicalFiniteStoppedEnergyCoupling
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    FiniteStoppedEnergyCoupling attempt :=
  FiniteStoppedEnergyCoupling.ofPrefixInvariant attempt
    (finiteStoppedPrefixInvariant attempt)

/-- The analytic certificate for the actual finite stopped path is
exactly its step and multiplier prefix invariant. The Lyapunov descent and the
initial and terminal rank bounds follow from this invariant. -/
structure CanonicalFiniteStoppedPathCertificate
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    : Type where
  /-- The actual stopped prefix obeys the step and multiplier bounds. -/
  invariant : FiniteStoppedPrefixInvariant attempt

/-- A finite stopped prefix invariant supplies the complete
canonical path certificate. -/
@[expose] def canonicalFiniteStoppedPathCertificate_of_prefixInvariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt) :
    CanonicalFiniteStoppedPathCertificate attempt :=
  ⟨invariant⟩

/-- The canonical stopped attempt carries its analytic path
certificate without an additional pathwise-bound assumption. -/
@[expose] def canonicalFiniteStoppedPathCertificate
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    CanonicalFiniteStoppedPathCertificate attempt :=
  canonicalFiniteStoppedPathCertificate_of_prefixInvariant attempt
    (finiteStoppedPrefixInvariant attempt)

/-- A canonical certificate supplies the finite
Lyapunov telescope data on the exact stopped prefix. -/
@[expose] noncomputable def finitePrefixLyapunovData_of_canonicalCertificate
    (certificate : CanonicalFiniteStoppedPathCertificate attempt)
    (hK : 1 ≤ K) (omega : Ω) :
    LALM.Base.PrefixLyapunovData (h := h) (params := params)
      (canonicalPrefixLength attempt omega) := by
  refine {
    lyapunov := fun k ↦ canonicalFiniteLyapunov attempt k omega
    stepEnergy := fun k ↦ activeBaseStepIntegrand attempt k omega
    errorEnergy := fun k ↦ activeGradientErrorIntegrand attempt k omega
    lyapunov_one_le_initial := ?_
    lyapunov_lower_le_terminal := ?_
    descent := ?_
  }
  · exact canonicalFiniteLyapunov_one_le_initialPotentialBound
      attempt certificate.invariant hK omega
  · exact canonicalFiniteLyapunov_lowerBound_of_prefixInvariant
      attempt certificate.invariant hK omega
  · intro k hkPos hkPrefix
    exact canonicalFiniteLyapunovDescent_of_prefixInvariant attempt
      certificate.invariant omega hkPos hkPrefix

/-- A canonical certificate constructs the abstract stopped-path
witness from the actual absorbing state, prefix, Lyapunov values, and energy
observables. -/
@[expose] noncomputable def finiteStoppedPathWitness_of_canonicalCertificate
    (certificate : CanonicalFiniteStoppedPathCertificate attempt)
    (hK : 1 ≤ K) :
    StoppedPathWitness attempt := by
  refine {
    invariant := certificate.invariant
    prefixLength := canonicalPrefixLength attempt
    prefixLength_pos := canonicalPrefixLength_pos attempt hK
    prefixLength_le := canonicalPrefixLength_le attempt
    data := finitePrefixLyapunovData_of_canonicalCertificate certificate hK
    stepEnergy_eq_active := ?_
    errorEnergy_eq_active := ?_
    inactive_step_zero := ?_
    inactive_error_zero := ?_
    initial_step_bound := ?_
    initial_budget_nonneg := (initialStepBound_pos_of_stoppedAttempt attempt).le
  }
  · intro _omega _k _hk
    simp only [finitePrefixLyapunovData_of_canonicalCertificate]
  · intro _omega _k _hk
    simp only [finitePrefixLyapunovData_of_canonicalCertificate]
  · exact activeBaseStepIntegrand_eq_zero_of_canonicalPrefix_le attempt
  · exact activeGradientErrorIntegrand_eq_zero_of_canonicalPrefix_le attempt
  · intro omega
    simpa only [finitePrefixLyapunovData_of_canonicalCertificate] using
      canonicalInitialBaseStepIntegrand_le attempt certificate.invariant hK omega

/-- The canonical finite Lyapunov telescope controls the objective
at the retained first-exit endpoint by the deterministic threshold and the
actual stopped clipped-estimator energy. -/
theorem canonicalObjectiveAtFirstExit_le
    (certificate : CanonicalFiniteStoppedPathCertificate attempt)
    (hK : 1 ≤ K) (omega : Ω)
    (hfailure : omega ∉ attempt.successEvent) :
    f (firstExitPointOfFailure attempt omega hfailure) ≤
      LALM.Base.deterministicObjectiveBound h params +
        2 * LALM.Base.lyapunovErrorConstant h params *
          pathwiseGradientErrorEnergy attempt omega := by
  let N : ℕ := canonicalPrefixLength attempt omega
  let data := finitePrefixLyapunovData_of_canonicalCertificate
    certificate hK omega
  have hNpos : 1 ≤ N := by
    simpa only [N] using canonicalPrefixLength_pos attempt hK omega
  have hNle : N ≤ K := by
    simpa only [N] using canonicalPrefixLength_le attempt omega
  have hterminalData :=
    LALM.Base.PrefixLyapunovData.terminal_le_initial_plus_error data hNpos
      (by
        intro k hk
        simpa only [data, finitePrefixLyapunovData_of_canonicalCertificate] using
          activeBaseStepIntegrand_nonneg attempt k omega)
      (by
        intro k hk
        simpa only [data, finitePrefixLyapunovData_of_canonicalCertificate] using
          activeGradientErrorIntegrand_nonneg attempt k omega)
  have hterminal :
      canonicalFiniteLyapunov attempt N omega ≤
        LALM.Base.initialPotentialBound h params +
          2 * LALM.Base.lyapunovErrorConstant h params *
            pathwiseGradientErrorEnergy attempt omega := by
    have hinitial := data.lyapunov_one_le_initial
    dsimp only [data, finitePrefixLyapunovData_of_canonicalCertificate] at hterminalData hinitial
    have hsubset : Finset.range N ⊆ Finset.range K := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_of_lt_of_le
        (Finset.mem_range.mp hk) hNle)
    have hprefix :
        (∑ k ∈ Finset.range N,
            activeGradientErrorIntegrand attempt k omega) =
          ∑ k ∈ Finset.range K,
            activeGradientErrorIntegrand attempt k omega := by
      exact Finset.sum_subset hsubset (fun k hkK hkN ↦ by
        apply activeGradientErrorIntegrand_eq_zero_of_canonicalPrefix_le
          attempt omega k
        · exact Nat.not_lt.mp (by
            intro hk
            exact hkN (Finset.mem_range.mpr hk))
        · exact Finset.mem_range.mp hkK)
    have hterminalData' :
        canonicalFiniteLyapunov attempt N omega ≤
          canonicalFiniteLyapunov attempt 1 omega +
            2 * LALM.Base.lyapunovErrorConstant h params *
              (∑ k ∈ Finset.range N,
                activeGradientErrorIntegrand attempt k omega) := by
      exact hterminalData
    have hinitial' :
        canonicalFiniteLyapunov attempt 1 omega ≤
          LALM.Base.initialPotentialBound h params := by
      exact hinitial
    rw [hprefix] at hterminalData'
    change canonicalFiniteLyapunov attempt N omega ≤
      LALM.Base.initialPotentialBound h params +
        2 * LALM.Base.lyapunovErrorConstant h params *
          (∑ k ∈ Finset.range K,
            activeGradientErrorIntegrand attempt k omega)
    nlinarith
  have hspec := StoppedAttempt.firstExitEndpoint_spec_of_failure
    attempt omega hfailure
  let tau : ℕ := StoppedAttempt.firstExitEndpoint attempt omega
  have htauLe : tau ≤ K := by
    simpa only [tau] using hspec.2.1
  have hN_eq_tau : N = tau := by
    dsimp only [N, canonicalPrefixLength, tau]
    exact min_eq_right htauLe
  have hpoint :
      canonicalPointNat attempt N omega =
        firstExitPointOfFailure attempt omega hfailure := by
    rw [canonicalPointNat_eq_point attempt N hNle omega]
    unfold firstExitPointOfFailure
    apply congrArg (fun j : Fin (K + 1) ↦ attempt.point j omega)
    apply Fin.ext
    exact hN_eq_tau
  have hmultiplier :
      ‖canonicalMultiplierNat attempt N omega‖ ≤ params.multiplierBound := by
    rw [canonicalMultiplierNat_eq_multiplier attempt N hNle omega]
    exact certificate.invariant.multiplier_bound omega
      (⟨N, Nat.lt_succ_iff.mpr hNle⟩ : Fin (K + 1)) le_rfl
  have hobjective := objective_le_finiteActiveLyapunov_add_multiplierCorrection
    h params (canonicalPointNat attempt N omega)
      (canonicalMultiplierNat attempt N omega)
      (canonicalPreviousStep attempt N omega) hmultiplier
  have hobjective' :
      f (firstExitPointOfFailure attempt omega hfailure) ≤
        finiteActiveLyapunov h params
            (canonicalPointNat attempt N omega)
            (canonicalMultiplierNat attempt N omega)
            (canonicalPreviousStep attempt N omega) +
          params.multiplierBound ^ 2 / (2 * params.rho) := by
    rw [← hpoint]
    exact hobjective
  rw [LALM.Base.deterministicObjectiveBound_def]
  have hcanonical :
      finiteActiveLyapunov h params
          (canonicalPointNat attempt N omega)
          (canonicalMultiplierNat attempt N omega)
          (canonicalPreviousStep attempt N omega) =
        canonicalFiniteLyapunov attempt N omega := rfl
  rw [hcanonical] at hobjective'
  nlinarith [hobjective', hterminal]

/-- Every finite stopped path carried by a canonical certificate
inherits the objective bound at its actual first-exit endpoint. -/
theorem finiteStoppedObjectiveExitBound_of_canonicalCertificate
    (certificate : CanonicalFiniteStoppedPathCertificate attempt)
    (hK : 1 ≤ K) (path : FiniteStoppedPath attempt) :
    FiniteStoppedObjectiveExitBound path := by
  refine { objective_le := ?_ }
  intro omega hfailure
  exact canonicalObjectiveAtFirstExit_le certificate hK omega hfailure

/-- For a positive horizon, a stopped-path certificate yields a path with
the canonical initial step budget and gradient-error coefficient. -/
theorem finiteStoppedPath_exists_of_canonicalCertificate
    (certificate : CanonicalFiniteStoppedPathCertificate attempt)
    (hK : 1 ≤ K) :
    ∃ path : FiniteStoppedPath attempt,
      path.baseStepBudget = LALM.Base.initialStepBound h params ∧
        path.errorStepCoefficient =
          LALM.Base.errorStepConstant h params := by
  exact (finiteStoppedPathWitness_of_canonicalCertificate certificate hK).exists_path

/-- The actual finite prefix invariant alone yields the pathwise
energy interface with the canonical step budget and error coefficient. -/
theorem finiteStoppedPath_exists_of_prefixInvariant
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (hK : 1 ≤ K) :
    ∃ path : FiniteStoppedPath attempt,
      path.baseStepBudget = LALM.Base.initialStepBound h params ∧
        path.errorStepCoefficient =
          LALM.Base.errorStepConstant h params := by
  exact finiteStoppedPath_exists_of_canonicalCertificate
    (canonicalFiniteStoppedPathCertificate_of_prefixInvariant attempt invariant) hK

/-- A stopped attempt with a positive horizon yields a finite path with
the canonical step budget and gradient-error coefficient. -/
theorem finiteStoppedPath_exists
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 1 ≤ K) :
    ∃ path : FiniteStoppedPath attempt,
      path.baseStepBudget = LALM.Base.initialStepBound h params ∧
        path.errorStepCoefficient =
          LALM.Base.errorStepConstant h params := by
  exact finiteStoppedPath_exists_of_canonicalCertificate
    (canonicalFiniteStoppedPathCertificate attempt) hK

/-- A canonical stopped attempt supplies both a finite path and
a first-exit objective bound. -/
theorem finiteStoppedObjectiveExitBound_exists
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 1 ≤ K) :
    ∃ path : FiniteStoppedPath attempt, FiniteStoppedObjectiveExitBound path := by
  obtain ⟨path, _hbudget, _hcoefficient⟩ := finiteStoppedPath_exists attempt hK
  exact ⟨path,
    finiteStoppedObjectiveExitBound_of_canonicalCertificate
      (canonicalFiniteStoppedPathCertificate attempt) hK path⟩

/-- A stopped attempt with positive horizon and confidence yields a finite
path and an exit control at the scheduled average error bound divided by
confidence. -/
theorem finiteStoppedExitControl_exists_of_canonicalAttempt
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 1 ≤ K) (confidence_pos : 0 < confidence) :
    ∃ path : FiniteStoppedPath attempt,
      ∃ control : FiniteStoppedExitControl path,
        control.threshold =
          LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
            (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) /
              confidence := by
  obtain ⟨path, _hbudget, _hcoefficient⟩ := finiteStoppedPath_exists attempt hK
  obtain ⟨control, hthreshold⟩ :=
    finiteStoppedExitControl_exists_of_objectiveExitBound path
      (finiteStoppedObjectiveExitBound_of_canonicalCertificate
        (canonicalFiniteStoppedPathCertificate attempt) hK path)
      confidence_pos
  exact ⟨path, control, hthreshold⟩

end LALM.FiniteStopped.StoppedAttemptAnalysis

end
