/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionPathEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticPrefixBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticEstimatorBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average stochastic moments for corrected runs

For an admissible finite corrected run, the SPIDER recursion bounds the
accumulated squared gradient error by the refresh variance and a term
proportional to the accumulated squared base steps. Corrected descent
bounds the step sum in terms of the initial potential allowance and
the same accumulated gradient error.

When the product of the estimator and descent coefficients is at most
one half, the error term can be absorbed. Both horizon averages are then
bounded by terms proportional to the refresh variance divided by the
refresh batch size and the initial step bound divided by the horizon.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

namespace LALM.Correction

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

private lemma boundedPath_of_isAdmissiblePrefix
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hadm : run.IsAdmissiblePrefix K) (ω : Ω) :
    run.BoundedAdmissiblePath K ω := by
  have hnorm := run.admissiblePrefix_normBounds K hadm
  exact ⟨fun k hk ↦ (run.isAdmissiblePrefix_iff K).1 hadm k hk ω,
    fun k hk ↦ hnorm.1 k hk ω, fun k hk ↦ hnorm.2 k hk ω⟩

/-- Integrating the corrected pathwise telescope
bounds accumulated base-step mean square by accumulated estimator error. -/
private lemma accumulatedBaseStepMeanSquare_le
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAdmissiblePrefix K) :
    ∑ k ∈ Finset.range K, run.baseStepMeanSquare k ≤
      initialStepBound h params + errorStepConstant h params *
        ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by
  -- Integrate both finite sums using the owner-side moment integrability API.
  have hstepIntegrable (k : ℕ) (hk : k ∈ Finset.range K) :
      Integrable (fun ω ↦ ‖run.baseStep k ω‖ ^ 2) ℙ :=
    run.integrable_baseStepSquare h_admissible (Finset.mem_range.mp hk)
  have hstepsIntegrable :
      Integrable (fun ω ↦
        ∑ k ∈ Finset.range K, ‖run.baseStep k ω‖ ^ 2) ℙ :=
    integrable_finsetSum (Finset.range K) hstepIntegrable
  have herrorIntegrable (k : ℕ) (hk : k ∈ Finset.range K) :
      Integrable (fun ω ↦ ‖run.gradientError k ω‖ ^ 2) ℙ :=
    run.integrable_gradientErrorSquare h_admissible (Finset.mem_range.mp hk)
  have herrorsIntegrable :
      Integrable (fun ω ↦
        ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2) ℙ :=
    integrable_finsetSum (Finset.range K) herrorIntegrable
  have hrightIntegrable :
      Integrable (fun ω ↦ initialStepBound h params +
        errorStepConstant h params *
          ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2) ℙ :=
    (integrable_const _).add
      (herrorsIntegrable.const_mul (errorStepConstant h params))
  have hintegral := integral_mono hstepsIntegrable hrightIntegrable
    (fun ω ↦ (boundedPath_of_isAdmissiblePrefix run K h_admissible ω).sumBaseStepSq_le (by omega))
  have hstepIntegral :
      (∫ ω, ∑ k ∈ Finset.range K, ‖run.baseStep k ω‖ ^ 2 ∂ℙ) =
        ∑ k ∈ Finset.range K, run.baseStepMeanSquare k := by
    rw [integral_finsetSum (Finset.range K) hstepIntegrable]
    apply Finset.sum_congr rfl
    intro k hk
    rw [run.baseStepMeanSquare_def]
  have herrorIntegral :
      (∫ ω, ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) =
        ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by
    rw [integral_finsetSum (Finset.range K) herrorIntegrable]
    apply Finset.sum_congr rfl
    intro k hk
    rw [run.gradientErrorMeanSquare_def]
  have hrightIntegral :
      (∫ ω, initialStepBound h params + errorStepConstant h params *
          ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) =
        initialStepBound h params + errorStepConstant h params *
          ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by
    rw [integral_add (integrable_const _)
      (herrorsIntegrable.const_mul (errorStepConstant h params)),
      integral_const, integral_const_mul, herrorIntegral]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hstepIntegral, hrightIntegral] at hintegral
  exact hintegral

/-- The corrected initial base-step allowance is
nonnegative on every admissible prefix of length at least two. -/
private lemma initialStepBound_nonneg
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAdmissiblePrefix K) :
    0 ≤ initialStepBound h params := by
  -- Compare the first Lyapunov value with its uniform lower and upper bounds.
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure ℙ
  have hOne : 1 ≤ K := by omega
  have hpath := boundedPath_of_isAdmissiblePrefix run K h_admissible ω
  have hlower := (hpath.restrict hOne).lyapunovLowerBound_le (Nat.le_refl 1)
  have hupper := hpath.lyapunovOne_le_initialPotentialBound hOne
  have hgap :
      0 ≤ initialPotentialBound h params - lyapunovLowerBound h params := by
    linarith
  rw [initialStepBound_def]
  positivity

/-- Any corrected batch coefficient absorbed by one
half yields the standard average estimator-error bound. -/
theorem averageGradientErrorMeanSquare_le_of_batchCoefficient
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAdmissiblePrefix K)
    (h_batch :
      errorStepConstant h params *
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
            displacementFactor h params.delta ^ 2 / (b : ℝ)) ≤
        (1 : ℝ) / 2) :
    (∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K ≤
      2 * oracle.noiseLevel ^ 2 / B +
        initialStepBound h params / (errorStepConstant h params * K) := by
  -- Couple estimator recursion to the accumulated base-step energy estimate.
  have hspider := run.accumulatedGradientErrorMeanSquare_le K h_admissible
  have hsteps := accumulatedBaseStepMeanSquare_le run K hK h_admissible
  have hDpos := errorStepConstant_pos h params
  have hDzero : errorStepConstant h params ≠ 0 := hDpos.ne'
  have hD0nonneg := initialStepBound_nonneg run K hK h_admissible
  have herrorSumNonneg :
      0 ≤ ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k :=
    Finset.sum_nonneg fun k _ ↦ by
      rw [run.gradientErrorMeanSquare_def]
      exact integral_nonneg fun ω ↦ sq_nonneg ‖run.gradientError k ω‖
  have hcoefficientNonneg :
      0 ≤ (Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
        displacementFactor h params.delta ^ 2 / (b : ℝ) := by
    positivity
  have hstepsScaled :=
    mul_le_mul_of_nonneg_left hsteps hcoefficientNonneg
  have hspiderCombined :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        K * oracle.noiseLevel ^ 2 / B +
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
            displacementFactor h params.delta ^ 2 / (b : ℝ)) *
            (initialStepBound h params + errorStepConstant h params *
              ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) := by
    exact hspider.trans (add_le_add (le_refl _) hstepsScaled)
  have habsorbCommuted :
      ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          displacementFactor h params.delta ^ 2 / (b : ℝ)) *
          errorStepConstant h params ≤ (1 : ℝ) / 2 := by
    simpa only [mul_comm] using h_batch
  have habsorbError :=
    mul_le_mul_of_nonneg_right habsorbCommuted herrorSumNonneg
  have hcoefficientLe :
      (Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          displacementFactor h params.delta ^ 2 / (b : ℝ) ≤
        ((1 : ℝ) / 2) / errorStepConstant h params :=
    (le_div_iff₀ hDpos).2 habsorbCommuted
  have hinitialContribution :=
    mul_le_mul_of_nonneg_right hcoefficientLe hD0nonneg
  -- Expand once, absorb half the error sum, and solve the scalar inequality.
  have hspiderExpanded :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        K * oracle.noiseLevel ^ 2 / B +
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
            displacementFactor h params.delta ^ 2 / (b : ℝ)) *
            initialStepBound h params +
          (((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
              displacementFactor h params.delta ^ 2 / (b : ℝ)) *
            errorStepConstant h params) *
              ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by
    calc
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
          K * oracle.noiseLevel ^ 2 / B +
            ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
              displacementFactor h params.delta ^ 2 / (b : ℝ)) *
              (initialStepBound h params + errorStepConstant h params *
                ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) :=
        hspiderCombined
      _ = K * oracle.noiseLevel ^ 2 / B +
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
            displacementFactor h params.delta ^ 2 / (b : ℝ)) *
            initialStepBound h params +
          (((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
              displacementFactor h params.delta ^ 2 / (b : ℝ)) *
            errorStepConstant h params) *
              ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by ring
  have hinitialNormalized :
      ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          displacementFactor h params.delta ^ 2 / (b : ℝ)) *
          initialStepBound h params ≤
        initialStepBound h params / (2 * errorStepConstant h params) := by
    calc
      ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          displacementFactor h params.delta ^ 2 / (b : ℝ)) *
          initialStepBound h params ≤
          ((1 : ℝ) / 2) / errorStepConstant h params *
            initialStepBound h params := hinitialContribution
      _ = initialStepBound h params /
          (2 * errorStepConstant h params) := by
        field_simp [hDzero]
  have hboundExpanded :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        K * oracle.noiseLevel ^ 2 / B +
          initialStepBound h params / (2 * errorStepConstant h params) +
          (1 / 2 : ℝ) *
            ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k :=
    hspiderExpanded.trans
      (add_le_add
        (add_le_add (le_refl _) hinitialNormalized) habsorbError)
  have hpretotal :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        2 * (K * oracle.noiseLevel ^ 2 / B) +
          2 * (initialStepBound h params /
            (2 * errorStepConstant h params)) := by
    linarith
  have htotal :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        2 * (K * oracle.noiseLevel ^ 2 / B) +
          initialStepBound h params / errorStepConstant h params := by
    calc
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
          2 * (K * oracle.noiseLevel ^ 2 / B) +
            2 * (initialStepBound h params /
              (2 * errorStepConstant h params)) := hpretotal
      _ = 2 * (K * oracle.noiseLevel ^ 2 / B) +
          initialStepBound h params / errorStepConstant h params := by
        field_simp [hDzero]
  have hKreal : 0 < (K : ℝ) := by positivity
  apply (div_le_iff₀ hKreal).2
  calc
    ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        2 * (K * oracle.noiseLevel ^ 2 / B) +
          initialStepBound h params / errorStepConstant h params := htotal
    _ = (2 * oracle.noiseLevel ^ 2 / B +
        initialStepBound h params / (errorStepConstant h params * K)) * K := by
      field_simp [hDzero]

/-- An absorbed corrected batch coefficient also
yields the standard average base-step bound. -/
theorem averageBaseStepMeanSquare_le_of_batchCoefficient
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAdmissiblePrefix K)
    (h_batch :
      errorStepConstant h params *
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 *
            displacementFactor h params.delta ^ 2 / (b : ℝ)) ≤
        (1 : ℝ) / 2) :
    (∑ k ∈ Finset.range K, run.baseStepMeanSquare k) / K ≤
      2 * errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
        2 * initialStepBound h params / K := by
  -- Divide accumulated energy by the horizon and insert the error average.
  have hsteps := accumulatedBaseStepMeanSquare_le run K hK h_admissible
  have herrors := averageGradientErrorMeanSquare_le_of_batchCoefficient
    run K hK h_admissible h_batch
  have hDpos := errorStepConstant_pos h params
  have hDzero : errorStepConstant h params ≠ 0 := hDpos.ne'
  have hKreal : 0 < (K : ℝ) := by positivity
  have hKzero : (K : ℝ) ≠ 0 := hKreal.ne'
  have hstepsDivided := (div_le_div_iff_of_pos_right hKreal).2 hsteps
  have hstepsNormalized :
      (∑ k ∈ Finset.range K, run.baseStepMeanSquare k) / K ≤
        initialStepBound h params / K + errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) := by
    calc
      (∑ k ∈ Finset.range K, run.baseStepMeanSquare k) / K ≤
          (initialStepBound h params + errorStepConstant h params *
            ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K :=
        hstepsDivided
      _ = initialStepBound h params / K + errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) := by
        ring
  have herrorsScaledRaw := mul_le_mul_of_nonneg_left herrors hDpos.le
  have herrorsScaled :
      errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) ≤
        2 * errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
          initialStepBound h params / K := by
    calc
      errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) ≤
          errorStepConstant h params *
            (2 * oracle.noiseLevel ^ 2 / B +
              initialStepBound h params /
                (errorStepConstant h params * K)) := herrorsScaledRaw
      _ = 2 * errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
          initialStepBound h params / K := by
        field_simp [hDzero, hKzero]
  calc
    (∑ k ∈ Finset.range K, run.baseStepMeanSquare k) / K ≤
        initialStepBound h params / K + errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) :=
      hstepsNormalized
    _ ≤ initialStepBound h params / K +
        (2 * errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
          initialStepBound h params / K) :=
      add_le_add (le_refl _) herrorsScaled
    _ = 2 * errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
        2 * initialStepBound h params / K := by ring

end StochasticRun

end LALM.Correction

end
