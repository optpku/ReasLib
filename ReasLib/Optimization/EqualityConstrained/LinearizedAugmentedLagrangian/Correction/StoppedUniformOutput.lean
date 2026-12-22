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
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedOutput
public import ReasLib.MeasureTheory.Integral.Prod
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StochasticExit
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StochasticResidual
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.UniformOutput
public import ReasLib.Data.Finset.AdjacentSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform output residuals on stopped correction runs

The squared KKT residual of a uniformly sampled corrected iterate is integrated
over paths that survive localization through the horizon. Summing the fixed-index
comparisons against the neighboring step and estimator-error energies gives an
inverse-iteration bound for this restricted integral.

When stopped success coincides with terminal survival and the primal and multiplier
paths agree there, the stopped attempt's success-restricted residual numerator equals
the scheduled run's restricted uniform-output integral.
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
namespace StochasticRun

open SPIDER.Correction

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

namespace UniformOutput

open _root_.LALM.Correction.StochasticRun.Localization

/-- Terminal corrected survival supplies the
fixed-path residual comparison at every sampled index. -/
private lemma residualSq_le_of_survival
    (K : ℕ) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_region : RegionCondition h oracle params confidence X)
    (omega : Ω) (homega : omega ∈ survivalEvent run X K)
    (k : ℕ) (hk_pos : 1 ≤ k) (hk : k < K) :
    KKT.residual f c (run.point (k + 1) omega)
        (run.multiplier (k + 1) omega) ^ 2 ≤
      stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.baseStep k omega‖ ^ 2 + ‖run.baseStep (k - 1) omega‖ ^ 2 +
          ‖run.gradientError k omega‖ ^ 2 +
            ‖run.gradientError (k - 1) omega‖ ^ 2) := by
  -- Repackage the terminal pre-exit invariant as a bounded fixed path.
  have hraw := preExitPrefixBounds run X initial_mem h_region omega K homega
  have bounds : run.BoundedAdmissiblePath K omega := by
    constructor
    · intro j hj
      exact hraw.1 j (hj.trans (Nat.lt_succ_self K))
    · intro j hj
      exact hraw.2.1 j (hj.trans (Nat.lt_succ_self K))
    · intro j hj
      exact hraw.2.2 j (hj.trans (Nat.le_succ K))
  exact stochasticResidual_sq_le run bounds hk_pos hk

/-- A surviving fixed-index corrected residual
section is controlled by its four neighboring restricted energy integrals. -/
private lemma survivalRestrictedResidualSection_le
    (K : ℕ) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ) (hk_pos : 1 ≤ k) (hk : k < K) :
    (∫⁻ omega in survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c (run.point (k + 1) omega)
            (run.multiplier (k + 1) omega) ^ 2) ∂ℙ) ≤
      ENNReal.ofReal
        (stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
          ((∫ omega in survivalEvent run X K, ‖run.baseStep k omega‖ ^ 2 ∂ℙ) +
            (∫ omega in survivalEvent run X K,
              ‖run.gradientError k omega‖ ^ 2 ∂ℙ) +
            ((∫ omega in survivalEvent run X K,
              ‖run.baseStep (k - 1) omega‖ ^ 2 ∂ℙ) +
              ∫ omega in survivalEvent run X K,
                ‖run.gradientError (k - 1) omega‖ ^ 2 ∂ℙ))) := by
  let C : ℝ := stochasticResidualConstant h params.delta params.beta params.rho
    params.multiplierBound
  let moments : Ω → ℝ := fun omega ↦
    ‖run.baseStep k omega‖ ^ 2 + ‖run.baseStep (k - 1) omega‖ ^ 2 +
      ‖run.gradientError k omega‖ ^ 2 +
        ‖run.gradientError (k - 1) omega‖ ^ 2
  have hkPrev : k - 1 < K := by omega
  have hsurvivalK := nullMeasurableSet_survivalEvent run X hX K
  have hsubsetK : survivalEvent run X K ⊆ survivalEvent run X k :=
    survivalEvent_antitone run X (Nat.le_of_lt hk)
  have hsubsetPrev : survivalEvent run X K ⊆ survivalEvent run X (k - 1) :=
    survivalEvent_antitone run X (Nat.le_of_lt hkPrev)
  -- Obtain every restricted integrability fact from the stopped-process API.
  have hstepK : IntegrableOn (fun omega ↦ ‖run.baseStep k omega‖ ^ 2)
      (survivalEvent run X K) ℙ :=
    (integrableOn_baseStepSquare_preExit run X hX initial_mem h_region k).mono_set
      hsubsetK
  have hstepPrev : IntegrableOn (fun omega ↦ ‖run.baseStep (k - 1) omega‖ ^ 2)
      (survivalEvent run X K) ℙ :=
    (integrableOn_baseStepSquare_preExit run X hX initial_mem h_region (k - 1)).mono_set
      hsubsetPrev
  have herrorK : IntegrableOn (fun omega ↦ ‖run.gradientError k omega‖ ^ 2)
      (survivalEvent run X K) ℙ :=
    (integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k).mono_set
      hsubsetK
  have herrorPrev : IntegrableOn
      (fun omega ↦ ‖run.gradientError (k - 1) omega‖ ^ 2)
      (survivalEvent run X K) ℙ :=
    (integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region (k - 1)).mono_set
      hsubsetPrev
  have hmoments : IntegrableOn moments (survivalEvent run X K) ℙ :=
    ((hstepK.add hstepPrev).add herrorK).add herrorPrev
  have hC : 0 ≤ C := stochasticResidualConstant_nonneg h params
  have hright : IntegrableOn (fun omega ↦ C * moments omega)
      (survivalEvent run X K) ℙ := hmoments.const_mul C
  have hmomentsNonneg (omega : Ω) : 0 ≤ moments omega := by
    dsimp only [moments]
    positivity
  have hrightNonneg :
      0 ≤ᵐ[ℙ.restrict (survivalEvent run X K)] fun omega ↦ C * moments omega :=
    ae_of_all _ fun omega ↦ mul_nonneg hC (hmomentsNonneg omega)
  -- Normalize the integral of the four-term moment sum once.
  have hmomentsIntegral :
      (∫ omega in survivalEvent run X K, moments omega ∂ℙ) =
        (∫ omega in survivalEvent run X K, ‖run.baseStep k omega‖ ^ 2 ∂ℙ) +
          (∫ omega in survivalEvent run X K,
            ‖run.gradientError k omega‖ ^ 2 ∂ℙ) +
          ((∫ omega in survivalEvent run X K,
            ‖run.baseStep (k - 1) omega‖ ^ 2 ∂ℙ) +
            ∫ omega in survivalEvent run X K,
              ‖run.gradientError (k - 1) omega‖ ^ 2 ∂ℙ) := by
    have hfirst := integral_add hstepK hstepPrev
    have hsecond := integral_add (hstepK.add hstepPrev) herrorK
    have hthird := integral_add ((hstepK.add hstepPrev).add herrorK) herrorPrev
    have hsecond' :
        (∫ omega in survivalEvent run X K,
          ‖run.baseStep k omega‖ ^ 2 + ‖run.baseStep (k - 1) omega‖ ^ 2 +
            ‖run.gradientError k omega‖ ^ 2 ∂ℙ) =
          (∫ omega in survivalEvent run X K,
            ‖run.baseStep k omega‖ ^ 2 +
              ‖run.baseStep (k - 1) omega‖ ^ 2 ∂ℙ) +
            ∫ omega in survivalEvent run X K,
              ‖run.gradientError k omega‖ ^ 2 ∂ℙ := by
      simpa only [Pi.add_apply] using hsecond
    calc
      (∫ omega in survivalEvent run X K, moments omega ∂ℙ) =
          (∫ omega in survivalEvent run X K,
            ‖run.baseStep k omega‖ ^ 2 + ‖run.baseStep (k - 1) omega‖ ^ 2 +
              ‖run.gradientError k omega‖ ^ 2 ∂ℙ) +
            ∫ omega in survivalEvent run X K,
              ‖run.gradientError (k - 1) omega‖ ^ 2 ∂ℙ := by
        simpa only [moments, Pi.add_apply] using hthird
      _ = ((∫ omega in survivalEvent run X K,
              ‖run.baseStep k omega‖ ^ 2 +
                ‖run.baseStep (k - 1) omega‖ ^ 2 ∂ℙ) +
            ∫ omega in survivalEvent run X K,
              ‖run.gradientError k omega‖ ^ 2 ∂ℙ) +
            ∫ omega in survivalEvent run X K,
              ‖run.gradientError (k - 1) omega‖ ^ 2 ∂ℙ := by
        rw [hsecond']
      _ = (((∫ omega in survivalEvent run X K,
              ‖run.baseStep k omega‖ ^ 2 ∂ℙ) +
            ∫ omega in survivalEvent run X K,
              ‖run.baseStep (k - 1) omega‖ ^ 2 ∂ℙ) +
            ∫ omega in survivalEvent run X K,
              ‖run.gradientError k omega‖ ^ 2 ∂ℙ) +
            ∫ omega in survivalEvent run X K,
              ‖run.gradientError (k - 1) omega‖ ^ 2 ∂ℙ := by
        rw [hfirst]
      _ = (∫ omega in survivalEvent run X K, ‖run.baseStep k omega‖ ^ 2 ∂ℙ) +
          (∫ omega in survivalEvent run X K,
            ‖run.gradientError k omega‖ ^ 2 ∂ℙ) +
          ((∫ omega in survivalEvent run X K,
            ‖run.baseStep (k - 1) omega‖ ^ 2 ∂ℙ) +
            ∫ omega in survivalEvent run X K,
              ‖run.gradientError (k - 1) omega‖ ^ 2 ∂ℙ) := by ring
  calc
    (∫⁻ omega in survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c (run.point (k + 1) omega)
            (run.multiplier (k + 1) omega) ^ 2) ∂ℙ) ≤
        ∫⁻ omega in survivalEvent run X K,
          ENNReal.ofReal (C * moments omega) ∂ℙ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem₀ hsurvivalK] with omega homega
      apply ENNReal.ofReal_le_ofReal
      exact residualSq_le_of_survival K confidence X initial_mem run h_region
        omega homega k hk_pos hk
    _ = ENNReal.ofReal
        (∫ omega in survivalEvent run X K, C * moments omega ∂ℙ) :=
      (ofReal_integral_eq_lintegral_ofReal hright hrightNonneg).symm
    _ = ENNReal.ofReal
        (stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
          ((∫ omega in survivalEvent run X K, ‖run.baseStep k omega‖ ^ 2 ∂ℙ) +
            (∫ omega in survivalEvent run X K,
              ‖run.gradientError k omega‖ ^ 2 ∂ℙ) +
            ((∫ omega in survivalEvent run X K,
              ‖run.baseStep (k - 1) omega‖ ^ 2 ∂ℙ) +
              ∫ omega in survivalEvent run X K,
                ‖run.gradientError (k - 1) omega‖ ^ 2 ∂ℙ))) := by
      rw [integral_const_mul, hmomentsIntegral]

/-- The terminal-survival restricted corrected
uniform residual numerator has the canonical inverse-iteration bound. -/
lemma survivalRestrictedResidualLIntegral_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_region : RegionCondition h oracle params confidence X) :
    (∫⁻ output in Set.univ ×ˢ survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c (point run output) (multiplier run output) ^ 2)
          ∂LALM.StochasticRun.UniformOutput.measure K hK ℙ) ≤
      ENNReal.ofReal
        (stochasticComplexityConstant h oracle params / ((K : ℝ) - 1)) := by
  -- Use one common terminal survival set for all fixed-index sections.
  let S : Set Ω := survivalEvent run X K
  let C : ℝ := stochasticResidualConstant h params.delta params.beta params.rho
    params.multiplierBound
  let a : ℕ → ℝ := fun k ↦
    (∫ omega in S, ‖run.baseStep k omega‖ ^ 2 ∂ℙ) +
      ∫ omega in S, ‖run.gradientError k omega‖ ^ 2 ∂ℙ
  have hC : 0 ≤ C := stochasticResidualConstant_nonneg h params
  have ha (k : ℕ) : 0 ≤ a k := by
    dsimp only [a]
    exact add_nonneg (integral_nonneg fun omega ↦ sq_nonneg _)
      (integral_nonneg fun omega ↦ sq_nonneg _)
  -- Terminally restricted moments are dominated by their stopped energies.
  have hstepRestricted :
      (∑ k ∈ Finset.range K, ∫ omega in S, ‖run.baseStep k omega‖ ^ 2 ∂ℙ) ≤
        stoppedBaseStepEnergy run X K := by
    rw [stoppedBaseStepEnergy_def]
    apply Finset.sum_le_sum
    intro k hk
    have hklt : k < K := Finset.mem_range.mp hk
    have hsubset : S ⊆ survivalEvent run X k :=
      survivalEvent_antitone run X (Nat.le_of_lt hklt)
    have hintegrable :=
      integrableOn_baseStepSquare_preExit run X hX initial_mem h_region k
    exact setIntegral_mono_set hintegrable
      (ae_of_all _ fun omega ↦ sq_nonneg ‖run.baseStep k omega‖)
      (ae_of_all _ hsubset)
  have herrorRestricted :
      (∑ k ∈ Finset.range K,
        ∫ omega in S, ‖run.gradientError k omega‖ ^ 2 ∂ℙ) ≤
        stoppedGradientErrorEnergy run X K := by
    rw [stoppedGradientErrorEnergy_def]
    apply Finset.sum_le_sum
    intro k hk
    have hklt : k < K := Finset.mem_range.mp hk
    have hsubset : S ⊆ survivalEvent run X k :=
      survivalEvent_antitone run X (Nat.le_of_lt hklt)
    have hintegrable :=
      integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k
    exact setIntegral_mono_set hintegrable
      (ae_of_all _ fun omega ↦ sq_nonneg ‖run.gradientError k omega‖)
      (ae_of_all _ hsubset)
  have htotalRange :
      (∑ k ∈ Finset.range K, a k) ≤
        stoppedBaseStepEnergy run X K + stoppedGradientErrorEnergy run X K := by
    dsimp only [a]
    rw [Finset.sum_add_distrib]
    exact add_le_add hstepRestricted herrorRestricted
  have hstopped :=
    scheduledStoppedEnergyBounds K hK confidence X hX initial_mem run h_region
  have htotalAllowance :
      (∑ k ∈ Finset.range K, a k) ≤
        stepAverageConstant h oracle params + errorAverageConstant h oracle params :=
    htotalRange.trans (add_le_add hstopped.2 hstopped.1)
  have hadjacent := Finset.sum_adjacent_le_two_mul_sum_range a K hK ha
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hrealSum :
      (∑ k ∈ Finset.Icc 1 (K - 1), C * (a k + a (k - 1))) ≤
        stochasticComplexityConstant h oracle params := by
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1), C * (a k + a (k - 1))) =
          C * ∑ k ∈ Finset.Icc 1 (K - 1), (a k + a (k - 1)) := by
        rw [Finset.mul_sum]
      _ ≤ C * (2 * ∑ k ∈ Finset.range K, a k) :=
        mul_le_mul_of_nonneg_left hadjacent hC
      _ ≤ C * (2 * (stepAverageConstant h oracle params +
          errorAverageConstant h oracle params)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul_of_nonneg_left htotalAllowance htwoNonneg
      _ = stochasticComplexityConstant h oracle params := by
        rw [stochasticComplexityConstant_def]
        ring
  -- Sum the fixed-section estimates before dividing by the uniform cardinality.
  have htermNonneg (k : ℕ) (_hk : k ∈ Finset.Icc 1 (K - 1)) :
      0 ≤ C * (a k + a (k - 1)) :=
    mul_nonneg hC (add_nonneg (ha k) (ha (k - 1)))
  have hfixedSum :
      (∑ k ∈ Finset.Icc 1 (K - 1),
        ∫⁻ omega in S,
          ENNReal.ofReal
            (KKT.residual f c (point run (k, omega))
              (multiplier run (k, omega)) ^ 2) ∂ℙ) ≤
        ENNReal.ofReal (stochasticComplexityConstant h oracle params) := by
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1),
        ∫⁻ omega in S,
          ENNReal.ofReal
            (KKT.residual f c (point run (k, omega))
              (multiplier run (k, omega)) ^ 2) ∂ℙ) ≤
          ∑ k ∈ Finset.Icc 1 (K - 1),
            ENNReal.ofReal (C * (a k + a (k - 1))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkbounds := Finset.mem_Icc.mp hk
        have hklt : k < K := by omega
        simpa only [S, C, a, point_apply, multiplier_apply] using
          survivalRestrictedResidualSection_le K confidence X hX initial_mem run
            h_region k hkbounds.1 hklt
      _ = ENNReal.ofReal
          (∑ k ∈ Finset.Icc 1 (K - 1), C * (a k + a (k - 1))) :=
        (ENNReal.ofReal_sum_of_nonneg htermNonneg).symm
      _ ≤ ENNReal.ofReal (stochasticComplexityConstant h oracle params) :=
        ENNReal.ofReal_le_ofReal hrealSum
  have huniform := LALM.StochasticRun.UniformOutput.setLIntegral_le_uniformAverage (ℙ := ℙ) K hK S
    (fun output ↦ ENNReal.ofReal
      (KKT.residual f c (point run output) (multiplier run output) ^ 2))
  have hcard : (Finset.Icc 1 (K - 1)).card = K - 1 := by
    simp only [Nat.card_Icc]
    omega
  have hKrealOne : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast (show 1 < K by omega)
  have hdenominator : 0 < (K : ℝ) - 1 := by linarith
  have hOneNonneg : (0 : ℝ) ≤ 1 := by norm_num
  calc
    (∫⁻ output in Set.univ ×ˢ survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c (point run output) (multiplier run output) ^ 2)
          ∂LALM.StochasticRun.UniformOutput.measure K hK ℙ) ≤
        (∑ k ∈ Finset.Icc 1 (K - 1),
          ∫⁻ omega in S,
            ENNReal.ofReal
              (KKT.residual f c (point run (k, omega))
                (multiplier run (k, omega)) ^ 2) ∂ℙ) /
          (Finset.Icc 1 (K - 1)).card := by
      simpa only [S] using huniform
    _ ≤ ENNReal.ofReal (stochasticComplexityConstant h oracle params) /
        (Finset.Icc 1 (K - 1)).card :=
      ENNReal.div_le_div_right hfixedSum _
    _ = ENNReal.ofReal
        (stochasticComplexityConstant h oracle params / ((K : ℝ) - 1)) := by
      rw [hcard, ENNReal.natCast_sub, Nat.cast_one,
        ENNReal.ofReal_div_of_pos hdenominator,
        ENNReal.ofReal_sub (K : ℝ) hOneNonneg,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]

section

open StoppedAttemptAnalysis

variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ} {hK : 2 ≤ K}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- If stopped success equals terminal survival and the primal and multiplier
paths agree through the horizon on that event, the finite-record residual
integrand equals the survival-restricted squared KKT residual almost everywhere
under the uniform selector and sampling law, provided `X ⊆ h.region`. -/
theorem stoppedResidualIntegrand_ae_eq
    (attempt : StoppedAttempt h oracle ℙ x₀ multiplier₀ params Q B b
      confidence K X)
    (run : SPIDER.Correction.ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (hsuccess : StoppedAttemptAnalysis.successEvent attempt =
      survivalEvent run X K)
    (hpoint : ∀ k ≤ K, ∀ omega,
      omega ∈ survivalEvent run X K →
        StoppedAttempt.point attempt k omega = run.point k omega)
    (hmultiplier : ∀ k ≤ K, ∀ omega,
      omega ∈ survivalEvent run X K →
        StoppedAttempt.multiplier attempt k omega = run.multiplier k omega)
    (hXregion : X ⊆ h.region) :
    (fun output : ℕ × Ω ↦ outputResidualIntegrand (h := h) K X
      (output.1, stoppedAttemptFiniteObservable attempt output.2)) =ᵐ[
        (LALM.StochasticRun.UniformOutput.indexLaw K hK).toMeasure.prod ℙ]
      fun output ↦
        (Set.univ ×ˢ survivalEvent run X K).indicator
          (fun output ↦ ENNReal.ofReal
            (KKT.residual f c
              (point run output)
              (multiplier run output) ^ 2))
          output := by
  let p := LALM.StochasticRun.UniformOutput.indexLaw K hK
  have hpSupport : ∀ᵐ k ∂p.toMeasure, k ∈ Finset.Icc 1 (K - 1) := by
    rw [ae_iff_of_countable]
    intro k hkMeasure
    by_contra hk
    have hpZero : p k = 0 := by
      simp only [p, LALM.StochasticRun.UniformOutput.indexLaw_def,
        PMF.uniformOnFinset_apply, ite_eq_right hk]
    have hsingleton : p.toMeasure {k} = p k :=
      PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k)
    exact hkMeasure (hsingleton.trans hpZero)
  have hpSupportLifted :
      ∀ᵐ output ∂p.toMeasure.prod ℙ,
        output.1 ∈ Finset.Icc 1 (K - 1) :=
    (Measure.quasiMeasurePreserving_fst (μ := p.toMeasure) (ν := ℙ)).ae
      hpSupport
  change _ =ᵐ[p.toMeasure.prod ℙ] _
  filter_upwards [hpSupportLifted] with output hindex
  let i := output.1
  let omega := output.2
  let record : stoppedAttemptOutputRecordType Ξ n m K :=
    (i, stoppedAttemptFiniteObservable attempt omega)
  change outputResidualIntegrand (h := h) K X record = _
  have hiBounds : i ∈ Finset.Icc 1 (K - 1) := by
    exact hindex
  have hi := Finset.mem_Icc.mp hiBounds
  have hiSuccLe : i + 1 ≤ K := by omega
  have hiSuccLt : i + 1 < K + 1 := by omega
  have hsuccessRecord :
      record ∈ successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X ↔
        omega ∈ survivalEvent run X K := by
    rw [mem_successfulOutputRecord_iff]
    change (i ∈ Finset.Icc 1 (K - 1) ∧
      stoppedAttemptFiniteObservable attempt omega ∈ successRecord K X) ↔ _
    rw [finiteObservable_mem_successRecord_iff, hsuccess]
    exact and_iff_right hiBounds
  by_cases hsurvival : omega ∈ survivalEvent run X K
  · have hrecord : record ∈
        successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X :=
      hsuccessRecord.mpr hsurvival
    have hselectedX : run.point (i + 1) omega ∈ X := by
      have hsurvivalPoints := hsurvival
      rw [mem_survivalEvent] at hsurvivalPoints
      exact hsurvivalPoints (i + 1) ⟨by omega, by omega⟩
    have hselectedRegion : run.point (i + 1) omega ∈ h.region :=
      hXregion hselectedX
    have hextension :
        KKT.residualExtension h
            (run.point (i + 1) omega, run.multiplier (i + 1) omega) =
          KKT.residual f c (run.point (i + 1) omega)
            (run.multiplier (i + 1) omega) :=
      KKT.residualExtension_eq h hselectedRegion
    have hpointSelected :
        record.2.2.1 (Fin.ofNat (K + 1) (i + 1)) =
          run.point (i + 1) omega := by
      rw [stoppedAttemptFiniteObservable_point attempt (i + 1) hiSuccLt omega,
        hpoint (i + 1) hiSuccLe omega hsurvival]
    have hmultiplierSelected :
        record.2.2.2.1 (Fin.ofNat (K + 1) (i + 1)) =
          run.multiplier (i + 1) omega := by
      rw [stoppedAttemptFiniteObservable_multiplier attempt (i + 1) hiSuccLt omega,
        hmultiplier (i + 1) hiSuccLe omega hsurvival]
    have hproduct : output ∈ Set.univ ×ˢ survivalEvent run X K :=
      ⟨Set.mem_univ _, hsurvival⟩
    rw [outputResidualIntegrand_def, Set.indicator_of_mem hrecord,
      Set.indicator_of_mem hproduct,
      hpointSelected, hmultiplierSelected,
      point_apply,
      multiplier_apply,
      hextension]
  · have hrecord : record ∉
        successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X := by
      intro hrecord
      exact hsurvival (hsuccessRecord.mp hrecord)
    have hproduct : output ∉ Set.univ ×ˢ survivalEvent run X K := by
      intro houtput
      exact hsurvival houtput.2
    rw [outputResidualIntegrand_def, Set.indicator_of_notMem hrecord,
      Set.indicator_of_notMem hproduct]

/-- If stopped success equals terminal survival and the primal and multiplier
paths agree through the horizon on that event, the stopped residual numerator
equals the scheduled run's uniform-output lower integral of the squared KKT
residual over terminal survival, for measurable `X ⊆ h.region`. -/
theorem successRestrictedResidualNumerator_eq_survivalIntegral
    (attempt : StoppedAttempt h oracle ℙ x₀ multiplier₀ params Q B b
      confidence K X)
    (run : SPIDER.Correction.ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (hsuccess : StoppedAttemptAnalysis.successEvent attempt =
      survivalEvent run X K)
    (hpoint : ∀ k ≤ K, ∀ omega,
      omega ∈ survivalEvent run X K →
        StoppedAttempt.point attempt k omega = run.point k omega)
    (hmultiplier : ∀ k ≤ K, ∀ omega,
      omega ∈ survivalEvent run X K →
        StoppedAttempt.multiplier attempt k omega = run.multiplier k omega)
    (hX : MeasurableSet X) (hXregion : X ⊆ h.region) :
    successRestrictedResidualNumerator attempt hK =
      ∫⁻ output in Set.univ ×ˢ survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c
            (point run output)
            (multiplier run output) ^ 2)
          ∂LALM.StochasticRun.UniformOutput.measure K hK ℙ := by
  let observable := stoppedAttemptFiniteObservable attempt
  let muIndex := (LALM.StochasticRun.UniformOutput.indexLaw K hK).toMeasure
  have hobservable : Measurable observable :=
    measurable_stoppedAttemptFiniteObservable attempt
  have hintegrand : Measurable
      (outputResidualIntegrand (h := h) K X) :=
    measurable_outputResidualIntegrand (Ξ := Ξ) (m := m) (h := h) K X hX
  have hreference : NullMeasurableSet
      (Set.univ ×ˢ survivalEvent run X K) (muIndex.prod ℙ) :=
    MeasurableSet.univ.nullMeasurableSet.prod
      (nullMeasurableSet_survivalEvent run X hX K)
  calc
    successRestrictedResidualNumerator attempt hK =
        ∫⁻ output, outputResidualIntegrand (h := h) K X output
          ∂muIndex.prod (ℙ.map observable) := by
      rw [successRestrictedResidualNumerator_def,
        stoppedAttemptOutputMeasure_def]
    _ = ∫⁻ output,
        outputResidualIntegrand (h := h) K X
          (output.1, observable output.2) ∂muIndex.prod ℙ := by
      exact MeasureTheory.lintegral_prod_map_right (ν := ℙ) muIndex observable hobservable
        (outputResidualIntegrand (h := h) K X) hintegrand
    _ = ∫⁻ output,
        (Set.univ ×ˢ survivalEvent run X K).indicator
          (fun output ↦ ENNReal.ofReal
            (KKT.residual f c
              (point run output)
              (multiplier run output) ^ 2))
          output ∂muIndex.prod ℙ := by
      exact lintegral_congr_ae
        (stoppedResidualIntegrand_ae_eq attempt run hsuccess hpoint hmultiplier
          hXregion)
    _ = ∫⁻ output in Set.univ ×ˢ survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c
            (point run output)
            (multiplier run output) ^ 2)
          ∂muIndex.prod ℙ := by
      exact lintegral_indicator₀ hreference _
    _ = ∫⁻ output in Set.univ ×ˢ survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c
            (point run output)
            (multiplier run output) ^ 2)
          ∂LALM.StochasticRun.UniformOutput.measure K hK ℙ := by
      rfl

end

end UniformOutput

end StochasticRun

end LALM.Correction

end
