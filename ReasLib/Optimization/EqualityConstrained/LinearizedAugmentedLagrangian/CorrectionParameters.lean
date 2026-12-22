/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.BaseParameters
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter bounds for LALM with a second-order correction

The corrected model, primal comparison, multiplier increment, and
stationarity estimates use constants that account for the displacement and
constraint error of the correction. Admissible parameters bound these
constants through inequalities on the step radius, proximal and penalty
parameters, and multiplier bound. Initialized parameters also bound the
initial multiplier and the scaled constraint residual.

In positive constraint dimension, the admissibility bounds for the base
method imply the corrected bounds with the same numerical parameters.
-/

public section

open scoped NNReal

namespace LALM.Correction

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- The corrected model-descent constant. -/
@[expose] noncomputable def modelConstant (h : EqualityConstrained.Regularity f c)
    (delta rho multiplierBound : ℝ) : ℝ :=
  h.gradientBound * stepConstant h +
    (h.gradientLipschitz / 2) * displacementFactor h delta ^ 2 +
    errorFactor h delta *
      (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
    (rho / 2) * errorFactor h delta ^ 2 * delta ^ 2

/-- The corrected model constant sums the objective, multiplier, and penalty contributions. -/
theorem modelConstant_def (h : EqualityConstrained.Regularity f c)
    (delta rho multiplierBound : ℝ) :
    modelConstant h delta rho multiplierBound =
      h.gradientBound * stepConstant h +
        (h.gradientLipschitz / 2) * displacementFactor h delta ^ 2 +
        errorFactor h delta *
          (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
        (rho / 2) * errorFactor h delta ^ 2 * delta ^ 2 := rfl

/-- The corrected primal-step constant. -/
@[expose] noncomputable def primalConstant (h : EqualityConstrained.Regularity f c)
    (delta beta rho : ℝ) : ℝ :=
  beta + rho * h.constraintGradientBound * errorFactor h delta * delta

/-- The corrected primal-step constant is the proximal parameter plus the scaled correction error. -/
theorem primalConstant_def (h : EqualityConstrained.Regularity f c)
    (delta beta rho : ℝ) :
    primalConstant h delta beta rho =
      beta + rho * h.constraintGradientBound * errorFactor h delta * delta := rfl

/-- The corrected comparison constant for the primal step. -/
@[expose] noncomputable def primalComparisonConstant (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) : ℝ :=
  primalConstant h delta beta rho +
    (h.gradientLipschitz + h.constraintGradientLipschitz * multiplierBound) *
      displacementFactor h delta

/-- The corrected primal comparison constant adds the displacement-scaled Lipschitz terms. -/
theorem primalComparisonConstant_def (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) :
    primalComparisonConstant h delta beta rho multiplierBound =
      primalConstant h delta beta rho +
        (h.gradientLipschitz + h.constraintGradientLipschitz * multiplierBound) *
          displacementFactor h delta := rfl

/-- The corrected multiplier-primal comparison constant. -/
@[expose] noncomputable def multiplierPrimalConstant
    (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) : ℝ :=
  (4 / h.licqModulus ^ 2) *
    max ((primalConstant h delta beta rho) ^ 2)
      ((primalComparisonConstant h delta beta rho multiplierBound) ^ 2)

/-- The multiplier-primal constant scales the larger squared primal coefficient by four over the squared LICQ modulus. -/
theorem multiplierPrimalConstant_def (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) :
    multiplierPrimalConstant h delta beta rho multiplierBound =
      (4 / h.licqModulus ^ 2) *
        max ((primalConstant h delta beta rho) ^ 2)
          ((primalComparisonConstant h delta beta rho multiplierBound) ^ 2) := rfl

/-- The corrected stationarity constant. -/
@[expose] noncomputable def stationarityConstant (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) : ℝ :=
  beta + rho * h.constraintGradientBound * errorFactor h delta * delta +
    (h.gradientLipschitz + h.constraintGradientLipschitz * multiplierBound) *
      displacementFactor h delta

/-- The stationarity constant combines the proximal, penalty, and displacement-scaled Lipschitz terms. -/
theorem stationarityConstant_def (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) :
    stationarityConstant h delta beta rho multiplierBound =
      beta + rho * h.constraintGradientBound * errorFactor h delta * delta +
        (h.gradientLipschitz + h.constraintGradientLipschitz * multiplierBound) *
          displacementFactor h delta := rfl

/-- The stationarity and primal comparison constants agree while retaining their
distinct analytical roles. -/
theorem stationarityConstant_eq_primalComparisonConstant
    (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) :
    stationarityConstant h delta beta rho multiplierBound =
      primalComparisonConstant h delta beta rho multiplierBound := rfl

/-- Positive scalar NR-LALM+SOC parameters satisfying the initialization-independent
admissibility bounds. -/
structure AdmissibleParameters (h : EqualityConstrained.Regularity f c) where
  /-- The corrected step-radius parameter. -/
  delta : NNRealˣ
  /-- The corrected proximal parameter. -/
  beta : NNRealˣ
  /-- The corrected penalty parameter. -/
  rho : NNRealˣ
  /-- The corrected multiplier bound. -/
  multiplierBound : NNRealˣ
  /-- The multiplier bound dominates the corrected parameter expression. -/
  parameterBound_le :
    ((h.gradientBound + beta * delta +
      rho * h.constraintGradientBound * errorFactor h delta * delta ^ 2) /
        h.licqModulus : ℝ) ≤ multiplierBound
  /-- The step radius satisfies the common comparison inequality. -/
  comparisonBound_le :
    (h.gradientBound / beta +
      3 * h.constraintGradientBound * multiplierBound /
        (beta + rho * h.licqModulus ^ 2) : ℝ) ≤ delta
  /-- The corrected model constant is at most three eighths of the proximal parameter. -/
  modelConstant_le : modelConstant h delta rho multiplierBound ≤ 3 * beta / 8
  /-- The penalty parameter dominates the corrected multiplier-primal constant. -/
  multiplierPrimalConstant_le :
    8 * multiplierPrimalConstant h delta beta rho multiplierBound / beta ≤ rho

namespace AdmissibleParameters

/-- Construct a corrected parameter certificate from explicit values and proofs of all
four initialization-independent inequalities. -/
def ofValues (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : NNRealˣ)
    (parameterBound_le :
      ((h.gradientBound + beta * delta +
        rho * h.constraintGradientBound * errorFactor h delta * delta ^ 2) /
          h.licqModulus : ℝ) ≤ multiplierBound)
    (comparisonBound_le :
      (h.gradientBound / beta +
        3 * h.constraintGradientBound * multiplierBound /
          (beta + rho * h.licqModulus ^ 2) : ℝ) ≤ delta)
    (modelConstant_le : modelConstant h delta rho multiplierBound ≤ 3 * beta / 8)
    (multiplierPrimalConstant_le :
      8 * multiplierPrimalConstant h delta beta rho multiplierBound / beta ≤ rho) :
    AdmissibleParameters h :=
  { delta
    beta
    rho
    multiplierBound
    parameterBound_le
    comparisonBound_le
    modelConstant_le
    multiplierPrimalConstant_le }

/-- The corrected parameters viewed in the real scalar domain used by the algorithm. -/
@[expose] def values {h : EqualityConstrained.Regularity f c}
    (params : AdmissibleParameters h) : ℝ × ℝ × ℝ × ℝ :=
  (params.delta, params.beta, params.rho, params.multiplierBound)

/-- The real-coordinate view lists the step radius, proximal parameter, penalty,
and multiplier bound in that order. -/
theorem values_def {h : EqualityConstrained.Regularity f c}
    (params : AdmissibleParameters h) :
    params.values =
      ((params.delta : ℝ), (params.beta : ℝ), (params.rho : ℝ),
        (params.multiplierBound : ℝ)) := rfl

/-- A corrected admissible parameter certificate exposes its positivity and four
initialization-independent inequalities. -/
theorem spec {h : EqualityConstrained.Regularity f c}
    (params : AdmissibleParameters h) :
    ((0 : ℝ) < params.delta ∧ (0 : ℝ) < params.beta ∧
      (0 : ℝ) < params.rho ∧ (0 : ℝ) < params.multiplierBound) ∧
    (((h.gradientBound + params.beta * params.delta +
      params.rho * h.constraintGradientBound * errorFactor h params.delta *
        params.delta ^ 2) / h.licqModulus : ℝ) ≤ params.multiplierBound ∧
      (h.gradientBound / params.beta +
        3 * h.constraintGradientBound * params.multiplierBound /
          (params.beta + params.rho * h.licqModulus ^ 2) : ℝ) ≤ params.delta ∧
      modelConstant h params.delta params.rho params.multiplierBound ≤
        3 * params.beta / 8 ∧
      8 * multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound / params.beta ≤ params.rho) := by
  -- Positivity comes from the unit-valued coordinates; the inequalities are fields.
  constructor
  · constructor
    · exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 params.delta.ne_zero)
    · constructor
      · exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 params.beta.ne_zero)
      · constructor
        · exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 params.rho.ne_zero)
        · exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 params.multiplierBound.ne_zero)
  · exact ⟨params.parameterBound_le, params.comparisonBound_le,
      params.modelConstant_le, params.multiplierPrimalConstant_le⟩

/-- On a nonempty regularity region with a positive-dimensional
constraint space, the constraint-gradient norm bound dominates the LICQ modulus. -/
private lemma licqModulus_le_constraintGradientBound
    {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) :
    (h.licqModulus : ℝ) ≤ h.constraintGradientBound := by
  -- Test both regularity bounds on a unit coordinate vector at a point of the region.
  obtain ⟨x, hx⟩ := h.nonempty_region
  let i : Fin m := ⟨0, hm⟩
  let u : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  have huNorm : ‖u‖ = 1 := by simp [u]
  calc
    (h.licqModulus : ℝ) = (h.licqModulus : ℝ) * ‖u‖ := by rw [huNorm, mul_one]
    _ ≤ ‖EqualityConstrained.constraintGradient c x u‖ := h.licqLowerBound x hx u
    _ ≤ ‖EqualityConstrained.constraintGradient c x‖ * ‖u‖ :=
      (EqualityConstrained.constraintGradient c x).le_opNorm u
    _ ≤ h.constraintGradientBound * ‖u‖ := by
      gcongr
      exact h.norm_constraintGradient_le x hx
    _ = h.constraintGradientBound := by rw [huNorm, mul_one]

/-- Base admissibility forces the normalized correction
radius `stepConstant h * delta` to be at most `1 / 8`. -/
private lemma stepConstant_mul_delta_le_eighth
    {h : EqualityConstrained.Regularity f c}
    (delta beta rho multiplierBound : NNRealˣ)
    (hBaseParameter :
      ((h.gradientBound + beta * delta +
        rho * h.constraintGradientBound * LALM.linearizationConstant h * delta ^ 2) /
          h.licqModulus : ℝ) ≤ multiplierBound)
    (hBaseModel :
      h.gradientLipschitz / 2 + LALM.linearizationConstant h *
        (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
        (rho / 2) * LALM.linearizationConstant h ^ 2 * delta ^ 2 ≤ (3 * beta / 8 : ℝ)) :
    stepConstant h * delta ≤ 1 / 8 := by
  have hsigmaPos : (0 : ℝ) < h.licqModulus :=
    NNReal.coe_pos.2 h.licqModulus_pos
  have hbetaPos : (0 : ℝ) < beta :=
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 beta.ne_zero)
  have hdeltaNonneg : (0 : ℝ) ≤ delta := by positivity
  have hrhoNonneg : (0 : ℝ) ≤ rho := by positivity
  have hmultiplierNonneg : (0 : ℝ) ≤ multiplierBound := by positivity
  have hlinearizationNonneg : 0 ≤ LALM.linearizationConstant h := by positivity
  have hparameterNumerator :=
    (div_le_iff₀ hsigmaPos).mp hBaseParameter
  have hbetaDelta :
      (beta : ℝ) * delta ≤
        (multiplierBound : ℝ) * h.licqModulus := by
    have hgradientNonneg : (0 : ℝ) ≤ h.gradientBound := by positivity
    have hconstraintGradientNonneg : (0 : ℝ) ≤ h.constraintGradientBound := by
      positivity
    calc
      (beta : ℝ) * delta ≤
          h.gradientBound + beta * delta +
            rho * h.constraintGradientBound * LALM.linearizationConstant h *
              delta ^ 2 := by
        have hremainingNonneg :
            0 ≤ (rho : ℝ) * h.constraintGradientBound *
              LALM.linearizationConstant h * delta ^ 2 := by positivity
        linarith
      _ ≤ (multiplierBound : ℝ) * h.licqModulus := hparameterNumerator
  have hmodel := hBaseModel
  have hlinearizationMultiplier :
      LALM.linearizationConstant h * multiplierBound ≤
        (beta : ℝ) / 8 := by
    have hgradientLipschitzNonneg : (0 : ℝ) ≤ h.gradientLipschitz := by positivity
    have hconstraintGradientNonneg : (0 : ℝ) ≤ h.constraintGradientBound := by
      positivity
    have hpenaltyTermNonneg :
        0 ≤ (rho : ℝ) / 2 * LALM.linearizationConstant h ^ 2 *
          delta ^ 2 := by positivity
    have hmixedTermNonneg :
        0 ≤ LALM.linearizationConstant h *
          ((rho : ℝ) * h.constraintGradientBound * delta) := by positivity
    nlinarith
  have hdeltaUpper :
      (delta : ℝ) ≤
        (multiplierBound : ℝ) * h.licqModulus / beta := by
    apply (le_div_iff₀ hbetaPos).mpr
    simpa only [mul_comm] using hbetaDelta
  have hstepConstantNonneg : 0 ≤ stepConstant h := by
    rw [stepConstant_def]
    positivity
  calc
    stepConstant h * delta ≤
        stepConstant h *
          ((multiplierBound : ℝ) * h.licqModulus / beta) := by
      gcongr
    _ = LALM.linearizationConstant h * multiplierBound / beta := by
      rw [stepConstant_def, LALM.linearizationConstant_def]
      norm_num [NNReal.coe_div]
      field_simp [ne_of_gt hsigmaPos]
    _ ≤ 1 / 8 := by
      apply (div_le_iff₀ hbetaPos).mpr
      nlinarith

/-- The corrected error factor is the base linearization
constant times the square of the normalized correction radius. -/
private lemma errorFactor_eq_linearizationConstant_mul_sq_stepConstant
    (h : EqualityConstrained.Regularity f c) (delta : ℝ) :
    errorFactor h delta = LALM.linearizationConstant h *
      (stepConstant h * delta) ^ 2 := by
  rw [errorFactor_def, errorConstant_def, stepConstant_def,
    LALM.linearizationConstant_def]
  norm_num [NNReal.coe_div]
  field_simp [ne_of_gt (NNReal.coe_pos.2 h.licqModulus_pos)]
  ring

/-- The corrected error factor is no larger than the
base linearization constant under base admissibility. -/
private lemma errorFactor_le_linearizationConstant
    {h : EqualityConstrained.Regularity f c}
    (delta beta rho multiplierBound : NNRealˣ)
    (hBaseParameter :
      ((h.gradientBound + beta * delta +
        rho * h.constraintGradientBound * LALM.linearizationConstant h * delta ^ 2) /
          h.licqModulus : ℝ) ≤ multiplierBound)
    (hBaseModel :
      h.gradientLipschitz / 2 + LALM.linearizationConstant h *
        (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
        (rho / 2) * LALM.linearizationConstant h ^ 2 * delta ^ 2 ≤ (3 * beta / 8 : ℝ)) :
    errorFactor h delta ≤ LALM.linearizationConstant h := by
  have ht := stepConstant_mul_delta_le_eighth delta beta rho multiplierBound hBaseParameter hBaseModel
  have htNonneg : 0 ≤ stepConstant h * (delta : ℝ) := by
    rw [stepConstant_def]
    positivity
  have hlinearizationNonneg : 0 ≤ LALM.linearizationConstant h := by positivity
  have htSq : (stepConstant h * (delta : ℝ)) ^ 2 ≤ 1 := by
    nlinarith
  rw [errorFactor_eq_linearizationConstant_mul_sq_stepConstant]
  calc
    LALM.linearizationConstant h * (stepConstant h * (delta : ℝ)) ^ 2 ≤
        LALM.linearizationConstant h * 1 :=
      mul_le_mul_of_nonneg_left htSq hlinearizationNonneg
    _ = LALM.linearizationConstant h := mul_one _

/-- A normalized radius at most `1 / 8` transports the
base model budget to the corrected model expression. -/
private lemma correctedModelExpression_le
    {t objectiveTerm multiplierTerm mixedTerm penaltyTerm parameterTerm beta : ℝ}
    (htNonneg : 0 ≤ t) (ht : t ≤ 1 / 8)
    (hmultiplierNonneg : 0 ≤ multiplierTerm)
    (hmixedNonneg : 0 ≤ mixedTerm)
    (hpenaltyNonneg : 0 ≤ penaltyTerm)
    (hbetaNonneg : 0 ≤ beta)
    (hparameter : parameterTerm + beta * t + mixedTerm * t ≤ multiplierTerm)
    (hmodel : objectiveTerm + 3 * multiplierTerm + mixedTerm + penaltyTerm ≤
      3 * beta / 8) :
    parameterTerm + objectiveTerm * (1 + t) ^ 2 +
        3 * multiplierTerm * t ^ 2 + mixedTerm * t ^ 2 +
          penaltyTerm * t ^ 4 ≤ 3 * beta / 8 := by
  have htSq : t ^ 2 ≤ t := by nlinarith
  have htFourth : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg (t ^ 2)]
  have hobjectiveUpper : objectiveTerm ≤ 3 * beta / 8 := by nlinarith
  have hinflationPolynomial : 2 * t + t ^ 2 ≤ 17 * t / 8 := by nlinarith
  have hobjectiveInflation :
      objectiveTerm * (2 * t + t ^ 2) ≤ beta * t := by
    have hinflationNonneg : 0 ≤ 2 * t + t ^ 2 := by nlinarith
    calc
      objectiveTerm * (2 * t + t ^ 2) ≤
          (3 * beta / 8) * (2 * t + t ^ 2) := by
        exact mul_le_mul_of_nonneg_right hobjectiveUpper hinflationNonneg
      _ ≤ (3 * beta / 8) * (17 * t / 8) := by
        gcongr
      _ ≤ beta * t := by nlinarith
  have hobjectiveCorrected :
      objectiveTerm * (1 + t) ^ 2 ≤ objectiveTerm + beta * t := by
    nlinarith
  have hmultiplierCorrected :
      3 * multiplierTerm * t ^ 2 ≤ 2 * multiplierTerm := by
    have : t ^ 2 ≤ 2 / 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hmultiplierNonneg]
  have hmixedCorrected : mixedTerm * t ^ 2 ≤ mixedTerm * t + mixedTerm := by
    nlinarith [mul_le_mul_of_nonneg_left htSq hmixedNonneg]
  have hpenaltyCorrected : penaltyTerm * t ^ 4 ≤ penaltyTerm := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left htFourth hpenaltyNonneg
  nlinarith

/-- The base parameter inequalities imply the corrected multiplier-bound inequality. -/
theorem parameterBound_le_of_baseBounds {h : EqualityConstrained.Regularity f c}
    (delta beta rho multiplierBound : NNRealˣ)
    (hBaseParameter :
      ((h.gradientBound + beta * delta +
        rho * h.constraintGradientBound * LALM.linearizationConstant h * delta ^ 2) /
          h.licqModulus : ℝ) ≤ multiplierBound)
    (hBaseModel :
      h.gradientLipschitz / 2 + LALM.linearizationConstant h *
        (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
        (rho / 2) * LALM.linearizationConstant h ^ 2 * delta ^ 2 ≤ (3 * beta / 8 : ℝ)) :
    (h.gradientBound + beta * delta +
      rho * h.constraintGradientBound * errorFactor h delta *
        delta ^ 2) / h.licqModulus ≤ multiplierBound := by
  -- Replace the corrected error factor by the larger base linearization constant.
  have hfactor := errorFactor_le_linearizationConstant delta beta rho multiplierBound hBaseParameter hBaseModel
  have hcoefficientNonneg :
      0 ≤ (rho : ℝ) * h.constraintGradientBound * delta ^ 2 := by
    positivity
  apply (div_le_iff₀ (NNReal.coe_pos.2 h.licqModulus_pos)).mpr
  calc
    (h.gradientBound : ℝ) + beta * delta +
        rho * h.constraintGradientBound * errorFactor h delta *
          delta ^ 2 ≤
        h.gradientBound + beta * delta +
          rho * h.constraintGradientBound * LALM.linearizationConstant h *
            delta ^ 2 := by
      gcongr
    _ ≤ (multiplierBound : ℝ) * h.licqModulus :=
      (div_le_iff₀ (NNReal.coe_pos.2 h.licqModulus_pos)).mp
        hBaseParameter

/-- The base model inequality implies its corrected counterpart. -/
theorem modelConstant_le_of_baseBounds {h : EqualityConstrained.Regularity f c}
    (delta beta rho multiplierBound : NNRealˣ)
    (hBaseParameter :
      ((h.gradientBound + beta * delta +
        rho * h.constraintGradientBound * LALM.linearizationConstant h * delta ^ 2) /
          h.licqModulus : ℝ) ≤ multiplierBound)
    (hBaseModel :
      h.gradientLipschitz / 2 + LALM.linearizationConstant h *
        (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
        (rho / 2) * LALM.linearizationConstant h ^ 2 * delta ^ 2 ≤ (3 * beta / 8 : ℝ)) :
    modelConstant h delta rho multiplierBound ≤
      3 * beta / 8 := by
  -- Normalize both model constants by the dimensionless correction radius.
  let t : ℝ := stepConstant h * delta
  let objectiveTerm : ℝ := h.gradientLipschitz / 2
  let multiplierTerm : ℝ := LALM.linearizationConstant h * multiplierBound
  let mixedTerm : ℝ :=
    rho * h.constraintGradientBound * LALM.linearizationConstant h * delta
  let penaltyTerm : ℝ :=
    rho / 2 * LALM.linearizationConstant h ^ 2 * delta ^ 2
  let parameterTerm : ℝ := h.gradientBound * stepConstant h
  have ht := stepConstant_mul_delta_le_eighth delta beta rho multiplierBound hBaseParameter hBaseModel
  have htNonneg : 0 ≤ t := by
    dsimp only [t]
    rw [stepConstant_def]
    positivity
  have hparameterNumerator :=
    (div_le_iff₀ (NNReal.coe_pos.2 h.licqModulus_pos)).mp hBaseParameter
  have hstepLinearization :
      stepConstant h * (h.licqModulus : ℝ) = LALM.linearizationConstant h := by
    rw [stepConstant_def, LALM.linearizationConstant_def]
    norm_num [NNReal.coe_div]
    field_simp [ne_of_gt (NNReal.coe_pos.2 h.licqModulus_pos)]
  have hparameterScaled :
      parameterTerm + (beta : ℝ) * t + mixedTerm * t ≤ multiplierTerm := by
    have hstepConstantNonneg : 0 ≤ stepConstant h := by
      rw [stepConstant_def]
      positivity
    have hscaled := mul_le_mul_of_nonneg_left hparameterNumerator hstepConstantNonneg
    dsimp only [parameterTerm, t, mixedTerm, multiplierTerm]
    calc
      (h.gradientBound : ℝ) * stepConstant h +
          beta * (stepConstant h * delta) +
          (rho * h.constraintGradientBound * LALM.linearizationConstant h *
            delta) * (stepConstant h * delta) =
          stepConstant h *
            (h.gradientBound + beta * delta +
              rho * h.constraintGradientBound * LALM.linearizationConstant h *
                delta ^ 2) := by ring
      _ ≤ stepConstant h *
          (multiplierBound * (h.licqModulus : ℝ)) := hscaled
      _ = LALM.linearizationConstant h * multiplierBound := by
        calc
          stepConstant h * (multiplierBound * (h.licqModulus : ℝ)) =
              (stepConstant h * (h.licqModulus : ℝ)) * multiplierBound := by
            ring
          _ = LALM.linearizationConstant h * multiplierBound := by
            rw [hstepLinearization]
  have hbaseModel :
      objectiveTerm + 3 * multiplierTerm + mixedTerm + penaltyTerm ≤
        3 * (beta : ℝ) / 8 := by
    dsimp only [objectiveTerm, multiplierTerm, mixedTerm, penaltyTerm]
    calc
      (h.gradientLipschitz : ℝ) / 2 +
          3 * (LALM.linearizationConstant h * multiplierBound) +
          rho * h.constraintGradientBound * LALM.linearizationConstant h *
            delta +
          rho / 2 * LALM.linearizationConstant h ^ 2 * delta ^ 2 =
          h.gradientLipschitz / 2 + LALM.linearizationConstant h *
            (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
            (rho / 2) * LALM.linearizationConstant h ^ 2 * delta ^ 2 := by ring
      _ ≤ 3 * (beta : ℝ) / 8 := hBaseModel
  have hmultiplierNonneg : 0 ≤ multiplierTerm := by
    dsimp only [multiplierTerm]
    positivity
  have hmixedNonneg : 0 ≤ mixedTerm := by
    dsimp only [mixedTerm]
    positivity
  have hpenaltyNonneg : 0 ≤ penaltyTerm := by
    dsimp only [penaltyTerm]
    positivity
  have hbetaNonneg : (0 : ℝ) ≤ beta := by positivity
  have hnormalized := correctedModelExpression_le htNonneg ht hmultiplierNonneg
    hmixedNonneg hpenaltyNonneg hbetaNonneg hparameterScaled hbaseModel
  have hfactor := errorFactor_eq_linearizationConstant_mul_sq_stepConstant
    h (delta : ℝ)
  rw [modelConstant_def, displacementFactor_def, hfactor]
  dsimp only [t, objectiveTerm, multiplierTerm, mixedTerm, penaltyTerm,
    parameterTerm] at hnormalized ⊢
  nlinarith

/-- In positive constraint dimension, the corrected primal and comparison
constants do not exceed their base counterparts under the scalar base bounds. -/
private lemma primalConstants_le_of_baseBounds
    {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m)
    (delta beta rho multiplierBound : NNRealˣ)
    (hBaseParameter :
      ((h.gradientBound + beta * delta +
        rho * h.constraintGradientBound * LALM.linearizationConstant h * delta ^ 2) /
          h.licqModulus : ℝ) ≤ multiplierBound)
    (hBaseModel :
      h.gradientLipschitz / 2 + LALM.linearizationConstant h *
        (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
        (rho / 2) * LALM.linearizationConstant h ^ 2 * delta ^ 2 ≤ (3 * beta / 8 : ℝ))
    (hBasePenalty :
      let basePrimal : ℝ := (beta : ℝ) + rho * h.constraintGradientBound *
            LALM.linearizationConstant h * delta
      let baseComparison : ℝ := basePrimal + h.gradientLipschitz +
          h.constraintGradientLipschitz * multiplierBound
      8 * ((4 / h.licqModulus ^ 2) * max (basePrimal ^ 2) (baseComparison ^ 2)) /
          beta ≤ (rho : ℝ)) :
    let basePrimal : ℝ := (beta : ℝ) + rho * h.constraintGradientBound *
          LALM.linearizationConstant h * delta
    let baseComparison : ℝ := basePrimal + h.gradientLipschitz +
        h.constraintGradientLipschitz * multiplierBound
    primalConstant h delta beta rho ≤
        basePrimal ∧
      primalComparisonConstant h delta beta rho multiplierBound ≤
        baseComparison := by
  let basePrimal : ℝ := (beta : ℝ) + rho * h.constraintGradientBound *
      LALM.linearizationConstant h * delta
  let baseComparison : ℝ := basePrimal + h.gradientLipschitz +
    h.constraintGradientLipschitz * multiplierBound
  change 8 * ((4 / h.licqModulus ^ 2) * max (basePrimal ^ 2) (baseComparison ^ 2)) /
    beta ≤ (rho : ℝ) at hBasePenalty
  change primalConstant h delta beta rho ≤ basePrimal ∧
    primalComparisonConstant h delta beta rho multiplierBound ≤ baseComparison
  -- The fourth base inequality supplies enough penalty to absorb displacement inflation.
  let t : ℝ := stepConstant h * delta
  let linearization : ℝ := LALM.linearizationConstant h
  let objectiveConstraintTerm : ℝ :=
    h.gradientLipschitz + h.constraintGradientLipschitz * multiplierBound
  let mixedTerm : ℝ :=
    rho * h.constraintGradientBound * linearization * delta
  have ht := stepConstant_mul_delta_le_eighth delta beta rho multiplierBound hBaseParameter hBaseModel
  have htNonneg : 0 ≤ t := by
    dsimp only [t]
    rw [stepConstant_def]
    positivity
  have htSq : t ^ 2 ≤ 1 / 64 := by nlinarith
  have hsigmaPos : (0 : ℝ) < h.licqModulus :=
    NNReal.coe_pos.2 h.licqModulus_pos
  have hbetaPos : (0 : ℝ) < beta :=
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 beta.ne_zero)
  have hboundModulus := licqModulus_le_constraintGradientBound (h := h) hm
  have hstepLinearization :
      stepConstant h * (h.licqModulus : ℝ) = linearization := by
    dsimp only [linearization]
    rw [stepConstant_def, LALM.linearizationConstant_def]
    norm_num [NNReal.coe_div]
    field_simp [ne_of_gt hsigmaPos]
  have htModulus : t * (h.licqModulus : ℝ) =
      linearization * delta := by
    calc
      t * (h.licqModulus : ℝ) =
          (stepConstant h * (h.licqModulus : ℝ)) * delta := by
        dsimp only [t]
        ring
      _ = linearization * delta := by rw [hstepLinearization]
  have hbaseMultiplierScaled := (div_le_iff₀ hbetaPos).mp hBasePenalty
  have hcomparisonSq_le_max :
      baseComparison ^ 2 ≤
        max (basePrimal ^ 2)
          (baseComparison ^ 2) := le_max_right _ _
  have hcomparisonScaled :
      32 * baseComparison ^ 2 / (h.licqModulus : ℝ) ^ 2 ≤
        (rho : ℝ) * beta := by
    calc
      32 * baseComparison ^ 2 / (h.licqModulus : ℝ) ^ 2 =
          8 * ((4 / (h.licqModulus : ℝ) ^ 2) *
            baseComparison ^ 2) := by ring
      _ ≤ 8 * ((4 / (h.licqModulus : ℝ) ^ 2) *
          max (basePrimal ^ 2)
            (baseComparison ^ 2)) := by
        gcongr
      _ ≤ (rho : ℝ) * beta := hbaseMultiplierScaled
  have hcomparisonScaled' :
      32 * baseComparison ^ 2 ≤
        ((rho : ℝ) * beta) * (h.licqModulus : ℝ) ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hsigmaPos)).mp hcomparisonScaled
  have hobjectiveConstraintNonneg : 0 ≤ objectiveConstraintTerm := by
    dsimp only [objectiveConstraintTerm]
    positivity
  have hcomparisonFormula :
      baseComparison = beta + mixedTerm + objectiveConstraintTerm := by
    dsimp only [baseComparison, basePrimal, mixedTerm, linearization, objectiveConstraintTerm]
    ring
  have hbetaObjective_le_comparisonSq :
      (beta : ℝ) * objectiveConstraintTerm ≤
        baseComparison ^ 2 := by
    have hmixedNonneg : 0 ≤ mixedTerm := by
      dsimp only [mixedTerm, linearization]
      positivity
    rw [hcomparisonFormula]
    have hbeta_le : (beta : ℝ) ≤ beta + mixedTerm + objectiveConstraintTerm := by
      linarith only [hmixedNonneg, hobjectiveConstraintNonneg]
    have hobjective_le : objectiveConstraintTerm ≤ beta + mixedTerm + objectiveConstraintTerm := by
      linarith only [hbetaPos, hmixedNonneg]
    rw [pow_two]
    exact mul_le_mul hbeta_le hobjective_le hobjectiveConstraintNonneg
      (hbetaPos.le.trans hbeta_le)
  have hobjectivePenalty :
      32 * objectiveConstraintTerm ≤
        (rho : ℝ) * (h.licqModulus : ℝ) ^ 2 := by
    have hwithBeta :
        (beta : ℝ) * (32 * objectiveConstraintTerm) ≤
          beta * ((rho : ℝ) * (h.licqModulus : ℝ) ^ 2) := by
      calc
        (beta : ℝ) * (32 * objectiveConstraintTerm) ≤
            32 * baseComparison ^ 2 := by nlinarith only [hbetaObjective_le_comparisonSq]
        _ ≤ ((rho : ℝ) * beta) *
            (h.licqModulus : ℝ) ^ 2 := hcomparisonScaled'
        _ = beta * ((rho : ℝ) * (h.licqModulus : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_left hwithBeta hbetaPos
  have hpenaltyScale :
      (rho : ℝ) * (h.licqModulus : ℝ) ^ 2 ≤
        rho * h.constraintGradientBound * h.licqModulus := by
    have hscaledBound := mul_le_mul_of_nonneg_left hboundModulus
      (show 0 ≤ (rho : ℝ) * h.licqModulus by positivity)
    nlinarith only [hscaledBound]
  have hobjectiveAbsorbed :
      objectiveConstraintTerm ≤
        (rho : ℝ) * h.constraintGradientBound * h.licqModulus *
          (1 - t ^ 2) := by
    have hobjectiveSmall :
        objectiveConstraintTerm ≤
          ((rho : ℝ) * h.constraintGradientBound * h.licqModulus) / 32 := by
      have hthirtyTwoPos : (0 : ℝ) < 32 := by norm_num
      have hobjectivePenalty' :
          objectiveConstraintTerm * 32 ≤
            (rho : ℝ) * (h.licqModulus : ℝ) ^ 2 := by
        simpa only [mul_comm] using hobjectivePenalty
      apply (le_div_iff₀ hthirtyTwoPos).mpr
      exact le_trans hobjectivePenalty' hpenaltyScale
    have hscaleNonneg :
        0 ≤ (rho : ℝ) * h.constraintGradientBound * h.licqModulus := by
      positivity
    have hscaledSq := mul_le_mul_of_nonneg_left htSq hscaleNonneg
    nlinarith only [hobjectiveSmall, hscaledSq, hscaleNonneg]
  have hproductAbsorbed :
      objectiveConstraintTerm * t ≤ mixedTerm * (1 - t ^ 2) := by
    have hscaled := mul_le_mul_of_nonneg_right hobjectiveAbsorbed htNonneg
    have hmixedIdentity :
        (rho : ℝ) * h.constraintGradientBound * h.licqModulus * t =
          mixedTerm := by
      dsimp only [mixedTerm]
      calc
        (rho : ℝ) * h.constraintGradientBound * h.licqModulus * t =
            rho * h.constraintGradientBound * (t * h.licqModulus) := by ring
        _ = _ := by rw [htModulus]; ring
    calc
      objectiveConstraintTerm * t ≤
          ((rho : ℝ) * h.constraintGradientBound * h.licqModulus * (1 - t ^ 2)) * t :=
        hscaled
      _ = ((rho : ℝ) * h.constraintGradientBound * h.licqModulus * t) * (1 - t ^ 2) := by ring
      _ = mixedTerm * (1 - t ^ 2) := by rw [hmixedIdentity]
  have hfactorIdentity := errorFactor_eq_linearizationConstant_mul_sq_stepConstant
    h (delta : ℝ)
  constructor
  · -- The corrected primal constant replaces the base linearization factor by a smaller one.
    dsimp only [basePrimal]
    rw [primalConstant_def]
    gcongr
    exact errorFactor_le_linearizationConstant delta beta rho multiplierBound hBaseParameter hBaseModel
  · -- The loss in the mixed term absorbs the corrected displacement factor.
    rw [primalComparisonConstant_def, primalConstant_def,
      displacementFactor_def, hfactorIdentity]
    dsimp only [t, mixedTerm, linearization, objectiveConstraintTerm] at hproductAbsorbed
    dsimp only [baseComparison, basePrimal]
    nlinarith only [hproductAbsorbed]

/-- The base multiplier-primal inequality implies its corrected counterpart in
positive constraint dimension. -/
theorem multiplierPrimalConstant_le_of_baseBounds
    {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m)
    (delta beta rho multiplierBound : NNRealˣ)
    (hBaseParameter :
      ((h.gradientBound + beta * delta +
        rho * h.constraintGradientBound * LALM.linearizationConstant h * delta ^ 2) /
          h.licqModulus : ℝ) ≤ multiplierBound)
    (hBaseModel :
      h.gradientLipschitz / 2 + LALM.linearizationConstant h *
        (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
        (rho / 2) * LALM.linearizationConstant h ^ 2 * delta ^ 2 ≤ (3 * beta / 8 : ℝ))
    (hBasePenalty :
      let basePrimal : ℝ := (beta : ℝ) + rho * h.constraintGradientBound *
            LALM.linearizationConstant h * delta
      let baseComparison : ℝ := basePrimal + h.gradientLipschitz +
          h.constraintGradientLipschitz * multiplierBound
      8 * ((4 / h.licqModulus ^ 2) * max (basePrimal ^ 2) (baseComparison ^ 2)) /
          beta ≤ (rho : ℝ)) :
    8 * multiplierPrimalConstant h delta beta rho
      multiplierBound / beta ≤ rho := by
  let basePrimal : ℝ := (beta : ℝ) + rho * h.constraintGradientBound *
      LALM.linearizationConstant h * delta
  let baseComparison : ℝ := basePrimal + h.gradientLipschitz +
    h.constraintGradientLipschitz * multiplierBound
  change 8 * ((4 / h.licqModulus ^ 2) * max (basePrimal ^ 2) (baseComparison ^ 2)) /
    beta ≤ (rho : ℝ) at hBasePenalty
  -- Monotonicity of squares and `max` transfers the base fourth inequality.
  obtain ⟨hprimal, hcomparison⟩ := primalConstants_le_of_baseBounds hm delta beta rho multiplierBound
    hBaseParameter hBaseModel hBasePenalty
  have hprimalNonneg :
      0 ≤ primalConstant h delta beta rho := by
    rw [primalConstant_def, errorFactor_def, errorConstant_def]
    positivity
  have hcomparisonNonneg :
      0 ≤ primalComparisonConstant h delta beta rho
        multiplierBound := by
    rw [primalComparisonConstant_def, primalConstant_def, errorFactor_def,
      errorConstant_def, displacementFactor_def, stepConstant_def]
    positivity
  have hprimalSq :
      primalConstant h delta beta rho ^ 2 ≤
        basePrimal ^ 2 :=
    pow_le_pow_left₀ hprimalNonneg hprimal 2
  have hcomparisonSq :
      primalComparisonConstant h delta beta rho
          multiplierBound ^ 2 ≤
        baseComparison ^ 2 :=
    pow_le_pow_left₀ hcomparisonNonneg hcomparison 2
  have hmax := max_le_max hprimalSq hcomparisonSq
  calc
    8 * multiplierPrimalConstant h delta beta rho
        multiplierBound / beta ≤
        8 * ((4 / h.licqModulus ^ 2) *
          max (basePrimal ^ 2) (baseComparison ^ 2)) / beta := by
      rw [multiplierPrimalConstant_def]
      gcongr
    _ ≤ rho := hBasePenalty

/-- Construct corrected admissible parameters with the same four positive coordinates
from the uncorrected scalar bounds in positive constraint dimension. -/
@[expose] def ofBaseBounds {h : EqualityConstrained.Regularity f c} (hm : 0 < m)
    (delta beta rho multiplierBound : NNRealˣ)
    (hBaseParameter :
      ((h.gradientBound + beta * delta +
        rho * h.constraintGradientBound * LALM.linearizationConstant h * delta ^ 2) /
          h.licqModulus : ℝ) ≤ multiplierBound)
    (hBaseComparison :
      (h.gradientBound / beta +
        3 * h.constraintGradientBound * multiplierBound /
          (beta + rho * h.licqModulus ^ 2) : ℝ) ≤ delta)
    (hBaseModel :
      h.gradientLipschitz / 2 + LALM.linearizationConstant h *
        (3 * multiplierBound + rho * h.constraintGradientBound * delta) +
        (rho / 2) * LALM.linearizationConstant h ^ 2 * delta ^ 2 ≤ (3 * beta / 8 : ℝ))
    (hBasePenalty :
      let basePrimal : ℝ := (beta : ℝ) + rho * h.constraintGradientBound *
            LALM.linearizationConstant h * delta
      let baseComparison : ℝ := basePrimal + h.gradientLipschitz +
          h.constraintGradientLipschitz * multiplierBound
      8 * ((4 / h.licqModulus ^ 2) * max (basePrimal ^ 2) (baseComparison ^ 2)) /
          beta ≤ (rho : ℝ)) :
    AdmissibleParameters h :=
  { delta
    beta
    rho
    multiplierBound
    parameterBound_le :=
      parameterBound_le_of_baseBounds delta beta rho multiplierBound hBaseParameter hBaseModel
    comparisonBound_le := hBaseComparison
    modelConstant_le :=
      modelConstant_le_of_baseBounds delta beta rho multiplierBound hBaseParameter hBaseModel
    multiplierPrimalConstant_le :=
      multiplierPrimalConstant_le_of_baseBounds hm delta beta rho multiplierBound
        hBaseParameter hBaseModel hBasePenalty }

/-- The base parameter inequalities imply the corrected multiplier-bound inequality. -/
theorem parameterBound_le_of_base {h : EqualityConstrained.Regularity f c}
    (base : _root_.LALM.AdmissibleParameters h) :
    (h.gradientBound + base.beta * base.delta +
      base.rho * h.constraintGradientBound * errorFactor h base.delta *
        base.delta ^ 2) / h.licqModulus ≤ base.multiplierBound := by
  exact parameterBound_le_of_baseBounds base.delta base.beta base.rho base.multiplierBound
    base.parameterBound_le (by simpa only [_root_.LALM.modelConstant_def] using base.modelConstant_le)

/-- The base model inequality implies its corrected counterpart. -/
theorem modelConstant_le_of_base {h : EqualityConstrained.Regularity f c}
    (base : _root_.LALM.AdmissibleParameters h) :
    modelConstant h base.delta base.rho base.multiplierBound ≤
      3 * base.beta / 8 := by
  exact modelConstant_le_of_baseBounds base.delta base.beta base.rho base.multiplierBound
    base.parameterBound_le (by simpa only [_root_.LALM.modelConstant_def] using base.modelConstant_le)

/-- The base multiplier-primal inequality implies its corrected counterpart in
positive constraint dimension. -/
theorem multiplierPrimalConstant_le_of_base
    {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) (base : _root_.LALM.AdmissibleParameters h) :
    8 * multiplierPrimalConstant h base.delta base.beta base.rho
      base.multiplierBound / base.beta ≤ base.rho := by
  apply multiplierPrimalConstant_le_of_baseBounds hm base.delta base.beta base.rho
    base.multiplierBound base.parameterBound_le
    (by simpa only [_root_.LALM.modelConstant_def] using base.modelConstant_le)
  simpa only [_root_.LALM.multiplierPrimalConstant_def, _root_.LALM.primalComparisonConstant_def,
    _root_.LALM.primalConstant_def] using base.multiplierPrimalConstant_le

/-- In positive constraint dimension, convert the four base admissibility inequalities
to their corrected counterparts while preserving the numerical parameter tuple. -/
@[expose] def ofBase {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) (base : _root_.LALM.AdmissibleParameters h) :
    AdmissibleParameters h :=
  ofBaseBounds hm base.delta base.beta base.rho base.multiplierBound
    base.parameterBound_le base.comparisonBound_le
    (by simpa only [_root_.LALM.modelConstant_def] using base.modelConstant_le)
    (by simpa only [_root_.LALM.multiplierPrimalConstant_def, _root_.LALM.primalComparisonConstant_def,
      _root_.LALM.primalConstant_def] using base.multiplierPrimalConstant_le)

/-- The containment conversion preserves the complete numerical parameter tuple. -/
theorem ofBase_values {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) (base : _root_.LALM.AdmissibleParameters h) :
    (ofBase hm base).values =
      base.values := rfl

/-- The containment conversion preserves the step-radius parameter. -/
theorem ofBase_delta {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) (base : _root_.LALM.AdmissibleParameters h) :
    (ofBase hm base).delta = base.delta := rfl

/-- The containment conversion preserves the proximal parameter. -/
theorem ofBase_beta {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) (base : _root_.LALM.AdmissibleParameters h) :
    (ofBase hm base).beta = base.beta := rfl

/-- The containment conversion preserves the penalty parameter. -/
theorem ofBase_rho {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) (base : _root_.LALM.AdmissibleParameters h) :
    (ofBase hm base).rho = base.rho := rfl

/-- The containment conversion preserves the multiplier bound. -/
theorem ofBase_multiplierBound {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) (base : _root_.LALM.AdmissibleParameters h) :
    (ofBase hm base).multiplierBound =
      base.multiplierBound := rfl

end AdmissibleParameters

/-- Corrected admissible parameters together with the two bounds imposed by the
initialization data. -/
structure Parameters (h : EqualityConstrained.Regularity f c)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m)) extends AdmissibleParameters h where
  /-- The initial multiplier obeys the chosen multiplier bound. -/
  norm_multiplier₀_le : ‖multiplier₀‖ ≤ multiplierBound
  /-- The scaled initial constraint residual obeys the chosen multiplier bound. -/
  initialResidual_le : rho * ‖c x₀‖ ≤ multiplierBound

namespace Parameters

/-- Add the two initialization inequalities to a corrected admissible parameter
certificate. -/
def ofAdmissible (h : EqualityConstrained.Regularity f c)
    (x₀ : EuclideanSpace ℝ (Fin n)) (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (params : AdmissibleParameters h)
    (norm_multiplier₀_le : ‖multiplier₀‖ ≤ params.multiplierBound)
    (initialResidual_le : params.rho * ‖c x₀‖ ≤ params.multiplierBound) :
    Parameters h x₀ multiplier₀ :=
  { toAdmissibleParameters := params
    norm_multiplier₀_le
    initialResidual_le }

/-- An initialized corrected parameter certificate exposes its admissibility and
initialization conditions. -/
theorem spec {h : EqualityConstrained.Regularity f c}
    {x₀ : EuclideanSpace ℝ (Fin n)} {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    ((0 : ℝ) < params.delta ∧ (0 : ℝ) < params.beta ∧
      (0 : ℝ) < params.rho ∧ (0 : ℝ) < params.multiplierBound) ∧
    (((h.gradientBound + params.beta * params.delta +
      params.rho * h.constraintGradientBound * errorFactor h params.delta *
        params.delta ^ 2) / h.licqModulus : ℝ) ≤ params.multiplierBound ∧
      (h.gradientBound / params.beta +
        3 * h.constraintGradientBound * params.multiplierBound /
          (params.beta + params.rho * h.licqModulus ^ 2) : ℝ) ≤ params.delta ∧
      modelConstant h params.delta params.rho params.multiplierBound ≤
        3 * params.beta / 8 ∧
      8 * multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound / params.beta ≤ params.rho) ∧
    (‖multiplier₀‖ ≤ params.multiplierBound ∧
      params.rho * ‖c x₀‖ ≤ params.multiplierBound) :=
  ⟨params.toAdmissibleParameters.spec.1,
    ⟨params.toAdmissibleParameters.spec.2,
      ⟨params.norm_multiplier₀_le, params.initialResidual_le⟩⟩⟩

/-- In positive constraint dimension, convert initialized NR-LALM parameters to initialized
NR-LALM+SOC parameters while preserving the complete numerical tuple and initialization. -/
@[expose] def ofBase {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (base : _root_.LALM.Parameters h x₀ multiplier₀) :
    Parameters h x₀ multiplier₀ :=
  { toAdmissibleParameters :=
      AdmissibleParameters.ofBase hm base.toAdmissibleParameters
    norm_multiplier₀_le := base.norm_multiplier₀_le
    initialResidual_le := base.initialResidual_le }

/-- The initialized containment conversion preserves the step radius, proximal
parameter, penalty parameter, and multiplier bound. -/
theorem ofBase_values {h : EqualityConstrained.Regularity f c}
    (hm : 0 < m) {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (base : _root_.LALM.Parameters h x₀ multiplier₀) :
    (ofBase hm base).toAdmissibleParameters.values =
      base.toAdmissibleParameters.values := by
  exact AdmissibleParameters.ofBase_values hm base.toAdmissibleParameters

end Parameters

namespace StochasticRun.BoundedAdmissiblePath

variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- The corrected parameter inequality absorbs the
multiplier-primal coefficient after division by the penalty. -/
lemma multiplierPrimalConstant_div_rho_le_beta_div_eight
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) :
    multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho ≤
      params.beta / 8 := by
  -- Clear the two positive denominators in the stored parameter inequality.
  have hscaled :
      8 * multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound ≤ params.rho * params.beta :=
    (div_le_iff₀ params.toAdmissibleParameters.spec.1.2.1).1
      params.multiplierPrimalConstant_le
  apply (div_le_iff₀ params.toAdmissibleParameters.spec.1.2.2.1).2
  nlinarith

end StochasticRun.BoundedAdmissiblePath

end LALM.Correction
