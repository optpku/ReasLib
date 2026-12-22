/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.BaseResidual
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedLyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedSchedule
import ReasLib.Algebra.BigOperators.BoundedSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# KKT residual bounds for stopped LALM

At the endpoint of an active transition with an active predecessor, the squared
Karush–Kuhn–Tucker residual is bounded by a constant times the squared steps and
clipped estimator errors from those two transitions. Summing over the stopped
prefix counts each energy term at most twice. Integrating this bound and applying
the scheduled energy estimates gives a bound on the total expected residual
energy.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace LALM NNReal

namespace LALM.FiniteStopped.StoppedAttemptAnalysis

open LALM.FiniteStopped

universe u' v'

variable {n' m' : ℕ}
variable {Ξ' : Type u'} [MeasurableSpace Ξ'] {ν' : Measure Ξ'}
  [IsProbabilityMeasure ν']
variable {Ω' : Type v'} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']
variable {f' : EuclideanSpace ℝ (Fin n') → ℝ}
variable {c' : EuclideanSpace ℝ (Fin n') → EuclideanSpace ℝ (Fin m')}
variable {x₀' : EuclideanSpace ℝ (Fin n')}
variable {multiplier₀' : EuclideanSpace ℝ (Fin m')}
variable {h' : EqualityConstrained.Regularity f' c'}
variable {oracle' : EqualityConstrained.StochasticOracle f' h'.region ν'}
variable {params' : LALM.Parameters h' x₀' multiplier₀'}
variable {Q' B' b' : ℕ+} {confidence' : ℝ} {K' : ℕ}
variable {X' : Set (EuclideanSpace ℝ (Fin n'))}

/-- The canonical finite stopped prefix satisfies the stochastic
KKT residual estimate at every interior adjacent pair of transitions. -/
theorem canonicalFiniteStoppedResidualSquare_le_of_prefixInvariant
    (attempt : StoppedAttempt h' oracle' P' x₀' multiplier₀' params' Q' B' b'
      confidence' K' X')
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (omega : Ω') {k : ℕ}
    (hkPos : 1 ≤ k)
    (hkPrefix : k < canonicalPrefixLength attempt omega) :
    KKT.residual f' c' (attempt.point
        (⟨k + 1, by
          have hprefixLe := canonicalPrefixLength_le attempt omega
          omega⟩ : Fin (K' + 1)) omega)
        (attempt.multiplier
          (⟨k + 1, by
            have hprefixLe := canonicalPrefixLength_le attempt omega
            omega⟩ : Fin (K' + 1)) omega) ^ 2 ≤
      LALM.stochasticResidualConstant h' params'.delta params'.beta params'.rho
          params'.multiplierBound *
        (activeBaseStepIntegrand attempt k omega +
          activeBaseStepIntegrand attempt (k - 1) omega +
          activeGradientErrorIntegrand attempt k omega +
          activeGradientErrorIntegrand attempt (k - 1) omega) := by
  have hprefixLe : canonicalPrefixLength attempt omega ≤ K' :=
    canonicalPrefixLength_le attempt omega
  have hK : 1 ≤ K' := by omega
  let previous : Fin K' := ⟨k - 1, by omega⟩
  let current : Fin K' := ⟨k, by omega⟩
  have hpreviousPrefix : previous.1 < canonicalPrefixLength attempt omega := by
    dsimp only [previous]
    omega
  have hcurrentPrefix : current.1 < canonicalPrefixLength attempt omega := by
    dsimp only [current]
    exact hkPrefix
  have hactivePrevious : attempt.activeAt previous.castSucc omega :=
    (activeAt_iff_lt_canonicalPrefixLength attempt omega previous.1 previous.isLt).2
      hpreviousPrefix
  have hactiveCurrent : attempt.activeAt current.castSucc omega :=
    (activeAt_iff_lt_canonicalPrefixLength attempt omega current.1 current.isLt).2
      hcurrentPrefix
  have hprevSucc : previous.succ = current.castSucc := by
    apply Fin.ext
    change (k - 1) + 1 = k
    omega
  have hpointPreviousSucc := point_succ_eq_add_baseStep attempt previous omega
  have hpoint :
      attempt.point current.castSucc omega =
        attempt.point previous.castSucc omega + attempt.baseStep previous omega := by
    rw [← hprevSucc]
    exact hpointPreviousSucc
  have hpointCurrentSucc := point_succ_eq_add_baseStep attempt current omega
  have hpreviousStep : ‖attempt.baseStep previous omega‖ ≤ params'.delta :=
    invariant.step_bound omega previous hpreviousPrefix
  have hcurrentStep : ‖attempt.baseStep current omega‖ ≤ params'.delta :=
    invariant.step_bound omega current hcurrentPrefix
  have hpreviousMultiplier :
      ‖attempt.multiplier previous.castSucc omega‖ ≤ params'.multiplierBound := by
    apply invariant.multiplier_bound omega previous.castSucc
    change k - 1 ≤ canonicalPrefixLength attempt omega
    omega
  have hcurrentMultiplier :
      ‖attempt.multiplier current.castSucc omega‖ ≤ params'.multiplierBound := by
    apply invariant.multiplier_bound omega current.castSucc
    change k ≤ canonicalPrefixLength attempt omega
    omega
  have hmultiplierPreviousUpdate :=
    multiplier_succ_eq_actual_of_prefix_invariant attempt invariant omega previous
      hpreviousPrefix
  have hmultiplierUpdate :
      attempt.multiplier current.castSucc omega =
        baseNextMultiplier c' params'.rho
          (attempt.point previous.castSucc omega)
          (attempt.multiplier previous.castSucc omega)
          (attempt.baseStep previous omega) := by
    rw [baseNextMultiplier_def, ← hpointPreviousSucc, ← hprevSucc]
    exact hmultiplierPreviousUpdate
  have hpreviousPointMem : attempt.point previous.castSucc omega ∈ X' :=
    point_mem_of_active attempt previous.castSucc omega hactivePrevious
  have hcurrentPointMem : attempt.point current.castSucc omega ∈ X' :=
    point_mem_of_active attempt current.castSucc omega hactiveCurrent
  have hsegmentPrevious := segment_subset_region_of_mem_X_of_step_bound attempt
    (attempt.point previous.castSucc omega) (attempt.baseStep previous omega)
    hpreviousPointMem hpreviousStep
  have hsegmentCurrent := segment_subset_region_of_mem_X_of_step_bound attempt
    (attempt.point current.castSucc omega) (attempt.baseStep current omega)
    hcurrentPointMem hcurrentStep
  have hpreviousMinimizes :=
    activeBaseStep_minimizes_model_of_active attempt previous omega hactivePrevious
  have hcurrentMinimizes :=
    activeBaseStep_minimizes_model_of_active attempt current omega hactiveCurrent
  have hnextMultiplierCurrentActual :
      attempt.multiplier current.succ omega =
        baseNextMultiplier c' params'.rho
          (attempt.point current.castSucc omega)
          (attempt.multiplier current.castSucc omega)
          (attempt.baseStep current omega) := by
    rw [baseNextMultiplier_def, ← hpointCurrentSucc]
    exact multiplier_succ_eq_actual_of_prefix_invariant attempt invariant omega
      current hcurrentPrefix
  have hmultiplierNext :
      ‖baseNextMultiplier c' params'.rho
          (attempt.point current.castSucc omega)
          (attempt.multiplier current.castSucc omega)
          (attempt.baseStep current omega)‖ ≤ params'.multiplierBound := by
    rw [← hnextMultiplierCurrentActual]
    apply invariant.multiplier_bound omega current.succ
    change k + 1 ≤ canonicalPrefixLength attempt omega
    omega
  have hresidual :=
    baseKKTResidualSquare_le_of_adjacentTransitions
      (f := f') (c := c') h' params'
      (attempt.point previous.castSucc omega)
      (attempt.point current.castSucc omega)
      (attempt.multiplier previous.castSucc omega)
      (attempt.multiplier current.castSucc omega)
      (clippedEstimateAt h' oracle' Q' B' b' previous.1
        (attempt.state previous.castSucc omega, attempt.batch previous.1 omega))
      (clippedEstimateAt h' oracle' Q' B' b' current.1
        (attempt.state current.castSucc omega, attempt.batch current.1 omega))
      (attempt.baseStep previous omega) (attempt.baseStep current omega)
      hpreviousMinimizes hcurrentMinimizes hpoint hmultiplierUpdate
      hsegmentPrevious hsegmentCurrent hpreviousStep hcurrentStep
      hcurrentMultiplier hmultiplierNext
  have hcurrentStepEnergy :=
    activeBaseStepIntegrand_eq_stepSquare_of_active attempt current omega
      hactiveCurrent
  have hpreviousStepEnergy :=
    activeBaseStepIntegrand_eq_stepSquare_of_active attempt previous omega
      hactivePrevious
  have hcurrentErrorEnergy :=
    activeGradientErrorIntegrand_eq_gradientErrorSquare_of_active attempt current
      omega hactiveCurrent
  have hpreviousErrorEnergy :=
    activeGradientErrorIntegrand_eq_gradientErrorSquare_of_active attempt previous
      omega hactivePrevious
  have hpreviousIndex : previous.1 + 1 = k := by
    dsimp only [previous]
    omega
  have hcurrentEndpointIndex :
      current.succ =
        (⟨k + 1, by
          have hprefixLe := canonicalPrefixLength_le attempt omega
          omega⟩ : Fin (K' + 1)) := by
    apply Fin.ext
    rfl
  calc
    KKT.residual f' c' (attempt.point
        (⟨k + 1, by
          have hprefixLe := canonicalPrefixLength_le attempt omega
          omega⟩ : Fin (K' + 1)) omega)
        (attempt.multiplier
          (⟨k + 1, by
            have hprefixLe := canonicalPrefixLength_le attempt omega
            omega⟩ : Fin (K' + 1)) omega) ^ 2 =
        KKT.residual f' c'
          (attempt.point current.castSucc omega + attempt.baseStep current omega)
          (baseNextMultiplier c' params'.rho
            (attempt.point current.castSucc omega)
            (attempt.multiplier current.castSucc omega)
            (attempt.baseStep current omega)) ^ 2 := by
      rw [← hcurrentEndpointIndex, hpointCurrentSucc, hnextMultiplierCurrentActual]
    _ ≤ LALM.stochasticResidualConstant h' params'.delta params'.beta params'.rho
          params'.multiplierBound *
        (‖attempt.baseStep current omega‖ ^ 2 +
          ‖attempt.baseStep previous omega‖ ^ 2 +
          ‖clippedEstimateAt h' oracle' Q' B' b' current.1
              (attempt.state current.castSucc omega, attempt.batch current.1 omega) -
            gradient f' (attempt.point current.castSucc omega)‖ ^ 2 +
          ‖clippedEstimateAt h' oracle' Q' B' b' previous.1
              (attempt.state previous.castSucc omega, attempt.batch previous.1 omega) -
            gradient f' (attempt.point previous.castSucc omega)‖ ^ 2) := hresidual
    _ = LALM.stochasticResidualConstant h' params'.delta params'.beta params'.rho
          params'.multiplierBound *
        (activeBaseStepIntegrand attempt k omega +
          activeBaseStepIntegrand attempt (k - 1) omega +
          activeGradientErrorIntegrand attempt k omega +
          activeGradientErrorIntegrand attempt (k - 1) omega) := by
      rw [← hcurrentStepEnergy, ← hpreviousStepEnergy,
        ← hcurrentErrorEnergy, ← hpreviousErrorEnergy]

/-- Under the stopped prefix invariant, the squared KKT residual at natural index
k + 1 is bounded by the adjacent step and estimator energies for each positive
k strictly inside the active prefix. -/
theorem canonicalFiniteStoppedResidualSquare_le_of_prefixInvariant_nat
    (attempt : StoppedAttempt h' oracle' P' x₀' multiplier₀' params' Q' B' b'
      confidence' K' X')
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (omega : Ω') {k : ℕ}
    (hkPos : 1 ≤ k)
    (hkPrefix : k < canonicalPrefixLength attempt omega) :
    KKT.residual f' c' (canonicalPointNat attempt (k + 1) omega)
        (canonicalMultiplierNat attempt (k + 1) omega) ^ 2 ≤
      LALM.stochasticResidualConstant h' params'.delta params'.beta params'.rho
          params'.multiplierBound *
        (activeBaseStepIntegrand attempt k omega +
          activeBaseStepIntegrand attempt (k - 1) omega +
          activeGradientErrorIntegrand attempt k omega +
          activeGradientErrorIntegrand attempt (k - 1) omega) := by
  have hprefixLe : canonicalPrefixLength attempt omega ≤ K' :=
    canonicalPrefixLength_le attempt omega
  have hendpointK : k + 1 ≤ K' := by omega
  have hfinite := canonicalFiniteStoppedResidualSquare_le_of_prefixInvariant
    (f' := f') (c' := c') attempt invariant omega hkPos hkPrefix
  rw [canonicalPointNat_eq_point attempt (k + 1) hendpointK omega,
    canonicalMultiplierNat_eq_multiplier attempt (k + 1) hendpointK omega]
  exact hfinite

/-- The stopped pathwise residual energy sums the globally extended squared KKT
residual at k + 1 over the positive active transition indices below the horizon. -/
@[expose] noncomputable def canonicalPathwiseResidualEnergy
    (attempt : StoppedAttempt h' oracle' P' x₀' multiplier₀' params' Q' B' b'
      confidence' K' X')
    (omega : Ω') : ℝ :=
    ∑ k ∈ Finset.Ico 1 K',
    if _hk : k < canonicalPrefixLength attempt omega then
      KKT.residualExtension h'
          (canonicalPointNat attempt (k + 1) omega,
            canonicalMultiplierNat attempt (k + 1) omega) ^ 2
    else 0

/-- The globally extended squared canonical residual
at one natural index is measurable. -/
theorem measurable_canonicalResidualSquare
    (attempt : StoppedAttempt h' oracle' P' x₀' multiplier₀' params' Q' B' b'
      confidence' K' X') (k : ℕ) :
    Measurable (fun omega ↦
      KKT.residualExtension h'
        (canonicalPointNat attempt k omega, canonicalMultiplierNat attempt k omega) ^ 2) := by
  exact (KKT.measurable_residualExtension h').comp
    ((measurable_canonicalPointNat attempt k).prodMk
      (measurable_canonicalMultiplierNat attempt k)) |>.pow_const 2

/-- The stopped canonical residual energy is
measurable as a finite sum of active residual sections. -/
theorem measurable_canonicalPathwiseResidualEnergy
    (attempt : StoppedAttempt h' oracle' P' x₀' multiplier₀' params' Q' B' b'
      confidence' K' X') :
    Measurable (canonicalPathwiseResidualEnergy attempt) := by
  unfold canonicalPathwiseResidualEnergy
  apply Finset.measurable_fun_sum
  intro k hk
  have hkK : k < K' := (Finset.mem_Ico.mp hk).2
  let kFin : Fin (K' + 1) := ⟨k, Nat.lt_succ_of_lt hkK⟩
  have hevent : MeasurableSet {omega : Ω' |
      k < canonicalPrefixLength attempt omega} := by
    have hactive : MeasurableSet {omega : Ω' | attempt.activeAt kFin omega} :=
      attempt.measurableSet_activeAt kFin
    have heq : {omega : Ω' | k < canonicalPrefixLength attempt omega} =
        {omega : Ω' | attempt.activeAt kFin omega} := by
      ext omega
      simpa only [Set.mem_ofPred_eq, kFin] using
        (activeAt_iff_lt_canonicalPrefixLength attempt omega k hkK).symm
    rw [heq]
    exact hactive
  have hres := measurable_canonicalResidualSquare attempt (k + 1)
  simp only [dite_eq_ite]
  exact Measurable.ite hevent hres measurable_const

/-- The canonical stopped residual energy is
nonnegative pathwise. -/
theorem canonicalPathwiseResidualEnergy_nonneg
    (attempt : StoppedAttempt h' oracle' P' x₀' multiplier₀' params' Q' B' b'
      confidence' K' X') (omega : Ω') :
    0 ≤ canonicalPathwiseResidualEnergy attempt omega := by
  unfold canonicalPathwiseResidualEnergy
  exact Finset.sum_nonneg fun k hk ↦ by
    split
    · exact sq_nonneg _
    · exact le_rfl

/-- The canonical stopped pathwise residual energy is bounded by
the stochastic residual constant times twice the total finite energies. -/
theorem canonicalPathwiseResidualEnergy_le_of_prefixInvariant
    (attempt : StoppedAttempt h' oracle' P' x₀' multiplier₀' params' Q' B' b'
      confidence' K' X')
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (hK : 2 ≤ K') (omega : Ω') :
    canonicalPathwiseResidualEnergy attempt omega ≤
      2 * LALM.stochasticResidualConstant h' params'.delta params'.beta params'.rho
          params'.multiplierBound *
        (pathwiseBaseStepEnergy attempt omega +
          pathwiseGradientErrorEnergy attempt omega) := by
  let C : ℝ := LALM.stochasticResidualConstant h' params'.delta params'.beta
    params'.rho params'.multiplierBound
  have hC : 0 ≤ C := by
    exact LALM.stochasticResidualConstant_nonneg h' params'.delta params'.beta
      params'.rho params'.multiplierBound
  let a : ℕ → ℝ := fun k ↦
    activeBaseStepIntegrand attempt k omega +
      activeGradientErrorIntegrand attempt k omega
  have ha (k : ℕ) : 0 ≤ a k := by
    dsimp only [a]
    exact add_nonneg
      (activeBaseStepIntegrand_nonneg attempt k omega)
      (activeGradientErrorIntegrand_nonneg attempt k omega)
  have hterm (k : ℕ) (hk : k ∈ Finset.Ico 1 K') :
      (if hp : k < canonicalPrefixLength attempt omega then
          KKT.residualExtension h'
              (canonicalPointNat attempt (k + 1) omega,
                canonicalMultiplierNat attempt (k + 1) omega) ^ 2
        else 0) ≤ C * (a k + a (k - 1)) := by
    have hkPos : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    by_cases hp : k < canonicalPrefixLength attempt omega
    · rw [dite_eq_left hp]
      have hregion := canonicalPointNat_succ_mem_region_of_prefixInvariant
        attempt invariant omega hp
      have hext :
          KKT.residualExtension h'
              (canonicalPointNat attempt (k + 1) omega,
                canonicalMultiplierNat attempt (k + 1) omega) =
            KKT.residual f' c' (canonicalPointNat attempt (k + 1) omega)
              (canonicalMultiplierNat attempt (k + 1) omega) := by
        exact KKT.residualExtension_eq h' hregion
      rw [hext]
      have hres := canonicalFiniteStoppedResidualSquare_le_of_prefixInvariant_nat
        (f' := f') (c' := c') attempt invariant omega hkPos hp
      dsimp only [C, a]
      calc
        KKT.residual f' c' (canonicalPointNat attempt (k + 1) omega)
              (canonicalMultiplierNat attempt (k + 1) omega) ^ 2 ≤
            C * (activeBaseStepIntegrand attempt k omega +
              activeBaseStepIntegrand attempt (k - 1) omega +
              activeGradientErrorIntegrand attempt k omega +
              activeGradientErrorIntegrand attempt (k - 1) omega) := hres
        _ = C * (a k + a (k - 1)) := by ring
    · rw [dite_eq_right hp]
      exact mul_nonneg hC (add_nonneg (ha k) (ha (k - 1)))
  have hadjacent := Finset.sum_adjacent_le_two_range a K' hK ha
  unfold canonicalPathwiseResidualEnergy
  calc
    (∑ k ∈ Finset.Ico 1 K',
        if hk : k < canonicalPrefixLength attempt omega then
          KKT.residualExtension h'
              (canonicalPointNat attempt (k + 1) omega,
                canonicalMultiplierNat attempt (k + 1) omega) ^ 2
        else 0) ≤
      ∑ k ∈ Finset.Ico 1 K', C * (a k + a (k - 1)) := by
        exact Finset.sum_le_sum fun k hk ↦ hterm k hk
    _ = C * ∑ k ∈ Finset.Ico 1 K', (a k + a (k - 1)) := by
      rw [Finset.mul_sum]
    _ ≤ C * (2 * ∑ k ∈ Finset.range K', a k) :=
      mul_le_mul_of_nonneg_left hadjacent hC
    _ = 2 * LALM.stochasticResidualConstant h' params'.delta params'.beta
          params'.rho params'.multiplierBound *
        (pathwiseBaseStepEnergy attempt omega +
          pathwiseGradientErrorEnergy attempt omega) := by
      dsimp only [C, a, pathwiseBaseStepEnergy, pathwiseGradientErrorEnergy]
      rw [Finset.sum_add_distrib]
      ring

/-- The stopped residual energy is integrable under the finite prefix invariant
when the horizon is at least two. -/
theorem integrable_canonicalPathwiseResidualEnergy_of_prefixInvariant
    (attempt : StoppedAttempt h' oracle' P' x₀' multiplier₀' params' Q' B' b'
      confidence' K' X')
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (hK : 2 ≤ K') :
    Integrable (canonicalPathwiseResidualEnergy attempt) P' := by
  let C : ℝ := LALM.stochasticResidualConstant h' params'.delta params'.beta
    params'.rho params'.multiplierBound
  have hbase := integrable_pathwiseBaseStepEnergy attempt invariant
  have herr := integrable_pathwiseGradientErrorEnergy attempt
  have hsum : Integrable (fun omega ↦
      pathwiseBaseStepEnergy attempt omega +
        pathwiseGradientErrorEnergy attempt omega) P' := hbase.add herr
  have hmajorant : Integrable (fun omega ↦
      2 * C * (pathwiseBaseStepEnergy attempt omega +
        pathwiseGradientErrorEnergy attempt omega)) P' := by
    simpa only [Pi.add_apply] using hsum.const_mul (2 * C)
  refine Integrable.mono' hmajorant
    (measurable_canonicalPathwiseResidualEnergy attempt).aestronglyMeasurable
    (ae_of_all P' fun omega ↦ ?_)
  have hbound := canonicalPathwiseResidualEnergy_le_of_prefixInvariant
    (f' := f') (c' := c') attempt invariant hK omega
  have hnonneg := canonicalPathwiseResidualEnergy_nonneg
    (f' := f') (c' := c') attempt omega
  simpa only [Real.norm_of_nonneg hnonneg, C] using hbound

/-- For a horizon of at least two, the finite stopped prefix invariant bounds the
integral of the residual energy by twice the stochastic residual constant times the
sum of the stopped step and estimator-error energies. -/
theorem integral_canonicalPathwiseResidualEnergy_le_of_prefixInvariant
    (attempt : StoppedAttempt h' oracle' P' x₀' multiplier₀' params' Q' B' b'
      confidence' K' X')
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (hK : 2 ≤ K') :
    (∫ omega, canonicalPathwiseResidualEnergy attempt omega ∂P') ≤
      2 * LALM.stochasticResidualConstant h' params'.delta params'.beta params'.rho
          params'.multiplierBound *
        (stoppedBaseStepEnergy attempt + stoppedGradientErrorEnergy attempt) := by
  let C : ℝ := LALM.stochasticResidualConstant h' params'.delta params'.beta
    params'.rho params'.multiplierBound
  have hresidual := integrable_canonicalPathwiseResidualEnergy_of_prefixInvariant
    (f' := f') (c' := c') attempt invariant hK
  have hbase := integrable_pathwiseBaseStepEnergy attempt invariant
  have herr := integrable_pathwiseGradientErrorEnergy attempt
  have hmajorant : Integrable (fun omega ↦
      2 * C * (pathwiseBaseStepEnergy attempt omega +
        pathwiseGradientErrorEnergy attempt omega)) P' := by
    simpa only [Pi.add_apply] using (hbase.add herr).const_mul (2 * C)
  have hpoint := canonicalPathwiseResidualEnergy_le_of_prefixInvariant
    (f' := f') (c' := c') attempt invariant hK
  calc
    (∫ omega, canonicalPathwiseResidualEnergy attempt omega ∂P') ≤
        ∫ omega, 2 * C * (pathwiseBaseStepEnergy attempt omega +
          pathwiseGradientErrorEnergy attempt omega) ∂P' :=
      integral_mono hresidual hmajorant hpoint
    _ = 2 * C *
        ((∫ omega, pathwiseBaseStepEnergy attempt omega ∂P') +
          ∫ omega, pathwiseGradientErrorEnergy attempt omega ∂P') := by
      rw [integral_const_mul, integral_add hbase herr]
    _ = 2 * LALM.stochasticResidualConstant h' params'.delta params'.beta
          params'.rho params'.multiplierBound *
        (stoppedBaseStepEnergy attempt + stoppedGradientErrorEnergy attempt) := by
      rw [integral_pathwiseBaseStepEnergy attempt invariant,
        integral_pathwiseGradientErrorEnergy attempt]

/-- For a scheduled stopped attempt with horizon at least two, the finite path and
SPIDER recursion with prescribed budget and error coefficient bound the full integral
of the residual energy by the stochastic complexity constant. -/
theorem finiteStoppedCanonicalResidualNumerator_le
    (attempt : SPIDER.StoppedScheduledAttempt h' oracle' P' x₀' multiplier₀'
      params' confidence' K' X')
    (hK : 2 ≤ K')
    (path : FiniteStoppedPath attempt)
    (recursion : FiniteStoppedSPIDERRecursion attempt)
    (hbudget : path.baseStepBudget =
      LALM.Base.initialStepBound h' params')
    (hcoefficient : path.errorStepCoefficient =
      LALM.Base.errorStepConstant h' params') :
    (∫ omega, canonicalPathwiseResidualEnergy attempt omega ∂P') ≤
      LALM.StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h' params'.delta params'.beta
          params'.rho params'.multiplierBound)
        oracle'.noiseLevel (LALM.Base.initialStepBound h' params') (LALM.Base.errorStepConstant h' params') := by
  have hresidual := integral_canonicalPathwiseResidualEnergy_le_of_prefixInvariant
    (f' := f') (c' := c') attempt path.invariant hK
  have henergy := finiteStoppedScheduledEnergyBounds attempt hK path recursion
    hbudget hcoefficient
  have hC : 0 ≤ LALM.stochasticResidualConstant h' params'.delta params'.beta
      params'.rho params'.multiplierBound :=
    LALM.stochasticResidualConstant_nonneg h' params'.delta params'.beta
      params'.rho params'.multiplierBound
  calc
    (∫ omega, canonicalPathwiseResidualEnergy attempt omega ∂P') ≤
        2 * LALM.stochasticResidualConstant h' params'.delta params'.beta
            params'.rho params'.multiplierBound *
          (stoppedBaseStepEnergy attempt + stoppedGradientErrorEnergy attempt) := hresidual
    _ ≤ 2 * LALM.stochasticResidualConstant h' params'.delta params'.beta
          params'.rho params'.multiplierBound *
        (LALM.StochasticComplexity.stepAverageConstant oracle'.noiseLevel
           (LALM.Base.initialStepBound h' params') (LALM.Base.errorStepConstant h' params') +
          LALM.StochasticComplexity.errorAverageConstant oracle'.noiseLevel
            (LALM.Base.initialStepBound h' params') (LALM.Base.errorStepConstant h' params')) := by
      apply mul_le_mul_of_nonneg_left
      · exact add_le_add henergy.2 henergy.1
      · exact (mul_nonneg (by norm_num) hC)
    _ = LALM.StochasticComplexity.complexityConstant
          (LALM.stochasticResidualConstant h' params'.delta params'.beta
            params'.rho params'.multiplierBound)
          oracle'.noiseLevel (LALM.Base.initialStepBound h' params') (LALM.Base.errorStepConstant h' params') := by
      rw [LALM.StochasticComplexity.complexityConstant_def]

end LALM.FiniteStopped.StoppedAttemptAnalysis

end
