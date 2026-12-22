/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import ReasLib.Probability.Entropy.Functional
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational duality for entropy

The entropy of a nonnegative function on a probability space is the maximum of its integrals
against normalized exponential tests. The logarithmic optimizer allows zero density off the
positive set, and exponential tilting gives the upper bound by entropy nonnegativity.
The same entropy is the extended-real supremum of normalized density-test scores.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace LogSobolev

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!
## EReal Integration Infrastructure
-/

/-- The Lebesgue integral of `exp U` for an extended-real test `U`. The constant
`⊥` test has mass zero, and the constant `⊤` test has infinite mass when `μ ≠ 0`. -/
def expIntegralEReal (μ : Measure Ω) (U : Ω → EReal) : ℝ≥0∞ :=
  ∫⁻ ω, (U ω).exp ∂μ

/-- The extended-real test `log Y - log mean` on `{Y > 0}` and `⊥` elsewhere.
For positive `mean`, its exponential is `Y / mean` on `{Y > 0}` and zero elsewhere. -/
def optimalU (Y : Ω → ℝ) (mean : ℝ) : Ω → EReal :=
  fun ω => if 0 < Y ω then ((log (Y ω) - log mean) : ℝ) else ⊥

/-- Measurability of optimalU -/
lemma optimalU_measurable (Y : Ω → ℝ) (hY_meas : Measurable Y) (mean : ℝ) :
    Measurable (optimalU Y mean) := by
  unfold optimalU
  apply Measurable.ite
  · exact measurableSet_lt measurable_const hY_meas
  · exact (hY_meas.log.sub measurable_const).coe_real_ereal
  · exact measurable_const

omit [MeasurableSpace Ω] in
/-- exp of optimalU: equals Y/mean when Y > 0, equals 0 when Y ≤ 0 -/
lemma exp_optimalU (Y : Ω → ℝ) (mean : ℝ) (hmean : 0 < mean) (ω : Ω) :
    (optimalU Y mean ω).exp = if 0 < Y ω then ENNReal.ofReal (Y ω / mean) else 0 := by
  unfold optimalU
  split_ifs with hY
  · -- Y ω > 0
    rw [EReal.exp_coe, exp_sub, exp_log hY, exp_log hmean, div_eq_mul_inv]
  · -- Y ω ≤ 0
    exact EReal.exp_bot

/-- The logarithmic test for an integrable, almost everywhere nonnegative `Y` of
positive mean on a probability space has unit exponential mass. -/
lemma expIntegralEReal_optimalU_eq_one [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ) :
    expIntegralEReal μ (optimalU Y (∫ ω, Y ω ∂μ)) = 1 := by
  unfold expIntegralEReal
  -- Compute the lintegral
  have h_exp : ∀ᵐ ω ∂μ, (optimalU Y (∫ ω', Y ω' ∂μ) ω).exp =
      ENNReal.ofReal (Y ω / ∫ ω', Y ω' ∂μ) := by
    filter_upwards [hY_nn] with ω hY_nn_ω
    rw [exp_optimalU Y _ hY_mean_pos]
    split_ifs with hY_pos
    · rfl
    · -- Y ω ≤ 0 but Y ω ≥ 0, so Y ω = 0
      have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
      simp [hY_zero]
  rw [lintegral_congr_ae h_exp]
  -- Now compute ∫⁻ ENNReal.ofReal (Y ω / E[Y])
  rw [← ENNReal.ofReal_one]
  -- ∫ Y / E[Y] = 1
  have h_div : ∫ ω, Y ω / ∫ ω', Y ω' ∂μ ∂μ = 1 := by
    have h_smul : ∫ ω, Y ω / (∫ ω', Y ω' ∂μ) ∂μ = (∫ ω, Y ω ∂μ) * (∫ ω', Y ω' ∂μ)⁻¹ := by
      simp_rw [div_eq_mul_inv]
      exact integral_mul_const_of_integrable hY_int
    rw [h_smul, mul_inv_cancel₀ (ne_of_gt hY_mean_pos)]
  rw [← h_div]
  -- Convert lintegral of ofReal to integral
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · exact hY_int.div_const _
  · filter_upwards [hY_nn] with ω hω
    exact div_nonneg hω (le_of_lt hY_mean_pos)

/-!
## Product U * Y for EReal × ℝ

When U : Ω → EReal and Y : Ω → ℝ, we compute E[U * Y].
The key property is ⊥ * 0 = 0 in EReal, so the {Y = 0} part contributes nothing.
-/

omit [MeasurableSpace Ω] in
/-- The product (optimalU Y mean) * Y equals (log Y - log mean) * Y when Y > 0,
    and equals 0 when Y = 0. Note: When Y < 0, this equals ⊤, but we only use this
    lemma when Y ≥ 0 a.e. -/
lemma optimalU_mul_Y (Y : Ω → ℝ) (mean : ℝ) (hY_nn : 0 ≤ Y) (ω : Ω) :
    (optimalU Y mean ω) * (Y ω : EReal) =
    if 0 < Y ω then ((log (Y ω) - log mean) * Y ω : ℝ) else 0 := by
  unfold optimalU
  split_ifs with hY
  · -- Y ω > 0
    simp only [EReal.coe_mul]
  · -- Y ω ≤ 0 and Y ω ≥ 0 (from hY_nn), so Y ω = 0
    push Not at hY
    have hY_zero : Y ω = 0 := le_antisymm hY (hY_nn ω)
    simp only [hY_zero, EReal.coe_zero, mul_zero]

omit [MeasurableSpace Ω] in
/-- Under Y ≥ 0, (optimalU * Y) takes real values -/
lemma optimalU_mul_Y_real (Y : Ω → ℝ) (hY_nn : 0 ≤ Y) (mean : ℝ) (ω : Ω) :
    ∃ r : ℝ, (optimalU Y mean ω) * (Y ω : EReal) = r := by
  rw [optimalU_mul_Y Y mean hY_nn ω]
  split_ifs with hY
  · exact ⟨_, rfl⟩
  · exact ⟨0, rfl⟩

/-- Under Y ≥ 0 a.e., (optimalU * Y) takes real values a.e. -/
lemma optimalU_mul_Y_real_ae (Y : Ω → ℝ) (hY_nn : 0 ≤ᵐ[μ] Y) (mean : ℝ) :
    ∀ᵐ ω ∂μ, ∃ r : ℝ, (optimalU Y mean ω) * (Y ω : EReal) = r := by
  filter_upwards [hY_nn] with ω hY_nn_ω
  -- Directly prove for this specific ω
  unfold optimalU
  split_ifs with hY
  · use (log (Y ω) - log mean) * Y ω
    rw [← EReal.coe_mul]
  · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY) hY_nn_ω
    simp only [hY_zero, EReal.coe_zero, mul_zero]
    exact ⟨0, rfl⟩

/-- The real value of (optimalU * Y) when Y ≥ 0 -/
def optimalU_mul_Y_toReal (Y : Ω → ℝ) (mean : ℝ) (ω : Ω) : ℝ :=
  if 0 < Y ω then (log (Y ω) - log mean) * Y ω else 0

omit [MeasurableSpace Ω] in
/-- For pointwise nonnegative `Y`, the real part of the extended-real product of
the logarithmic test with `Y` equals the explicit real integrand. -/
lemma optimalU_mul_Y_eq_toReal (Y : Ω → ℝ) (mean : ℝ) (hY_nn : 0 ≤ Y) (ω : Ω) :
    ((optimalU Y mean ω) * (Y ω : EReal)).toReal = optimalU_mul_Y_toReal Y mean ω := by
  unfold optimalU_mul_Y_toReal
  rw [optimalU_mul_Y Y mean hY_nn ω]
  split_ifs with hY
  · rfl
  · rfl

/-- On a probability space, the real integrand for the logarithmic test integrates
to the entropy of an almost everywhere nonnegative `Y` when `Y` and `Y * log Y`
are integrable. -/
lemma integral_optimalU_mul_Y_eq_entropy [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    ∫ ω, optimalU_mul_Y_toReal Y (∫ ω', Y ω' ∂μ) ω ∂μ = entropy μ Y := by
  unfold entropy optimalU_mul_Y_toReal
  -- We need to show:
  -- ∫ (if 0 < Y then (log Y - log E[Y]) * Y else 0) = ∫ Y log Y - E[Y] * log E[Y]
  have h_eq : ∀ᵐ ω ∂μ, (if 0 < Y ω then (log (Y ω) - log (∫ ω', Y ω' ∂μ)) * Y ω else 0) =
      Y ω * log (Y ω) - log (∫ ω', Y ω' ∂μ) * Y ω := by
    filter_upwards [hY_nn] with ω hY_nn_ω
    split_ifs with hY_pos
    · ring
    · -- Y ω = 0 (since Y ω ≥ 0 and not Y ω > 0)
      have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
      simp [hY_zero]
  rw [integral_congr_ae h_eq]
  have h_const_int : Integrable (fun ω => log (∫ ω', Y ω' ∂μ) * Y ω) μ :=
    hY_int.const_mul _
  rw [integral_sub hY_log_int h_const_int]
  -- ∫ log(E[Y]) * Y = log(E[Y]) * ∫ Y
  have h_const : ∫ ω, log (∫ ω', Y ω' ∂μ) * Y ω ∂μ = log (∫ ω', Y ω' ∂μ) * ∫ ω, Y ω ∂μ := by
    rw [← integral_const_mul]
  rw [h_const]
  ring

/-!
## Integral under Changed Measure (for lower bound)

Key lemmas for computing integrals when the measure is changed from μ to ν = (e^U)·μ.
This is used for the lower bound direction with real-valued U.
-/

/-- The changed measure e^U · μ as a withDensity measure (for real-valued U) -/
def expMeasure (μ : Measure Ω) (U : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (exp (U ω)))

/-- The exponential tilt of a probability measure by a real test `U` is a
probability measure if `exp U` is integrable with integral one. -/
lemma expMeasure_isProbabilityMeasure [IsProbabilityMeasure μ]
    (U : Ω → ℝ)
    (hU_int : ∫ ω, exp (U ω) ∂μ = 1)
    (hU_exp_integrable : Integrable (fun ω => exp (U ω)) μ) :
    IsProbabilityMeasure (expMeasure μ U) := by
  constructor
  simp only [expMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h : ∫⁻ ω, ENNReal.ofReal (exp (U ω)) ∂μ = ENNReal.ofReal (∫ ω, exp (U ω) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact hU_exp_integrable
    · exact Eventually.of_forall (fun ω => le_of_lt (exp_pos (U ω)))
  rw [h, hU_int, ENNReal.ofReal_one]

/-- Integral of f with respect to expMeasure equals integral of f * e^U with respect to μ -/
lemma integral_expMeasure (U f : Ω → ℝ) (hU_meas : Measurable U) :
    ∫ ω, f ω ∂(expMeasure μ U) = ∫ ω, f ω * exp (U ω) ∂μ := by
  simp only [expMeasure]
  have hf_meas : Measurable (fun ω => ENNReal.ofReal (exp (U ω))) :=
    hU_meas.exp.ennreal_ofReal
  have hf_lt_top : ∀ᵐ ω ∂μ, ENNReal.ofReal (exp (U ω)) < ⊤ := by
    filter_upwards with ω
    exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt_top]
  congr 1
  ext ω
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (le_of_lt (exp_pos (U ω)))]
  ring

/-!
## Key Identity: Ent(Y) - E[UY] = Ent_{e^U·P}[Y·e^{-U}]

This identity is the heart of the duality proof (for real-valued U).
-/

/-- Subtracting the integral of `U * Y` from the entropy of `Y` gives the entropy
of `Y * exp (-U)` under the exponential tilt. Here `U` and `Y` are measurable,
`Y` is almost everywhere nonnegative, the original measure is a probability measure,
`exp U` has integral one, and `U * Y` and `Y * log Y` are integrable. -/
lemma entropy_sub_eq_entropy_expMeasure [IsProbabilityMeasure μ]
    (U Y : Ω → ℝ) (hU_meas : Measurable U) (_hY_meas : Measurable Y)
    (_hU_exp_int : ∫ ω, exp (U ω) ∂μ = 1)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hUY_int : Integrable (fun ω => U ω * Y ω) μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    entropy μ Y - ∫ ω, U ω * Y ω ∂μ =
    entropy (expMeasure μ U) (fun ω => Y ω * exp (-U ω)) := by
  let ν := expMeasure μ U
  unfold entropy
  -- First compute ∫ g dν = ∫ Y dμ where g = Y * e^{-U}
  have h_int_g : ∫ ω, Y ω * exp (-U ω) ∂ν = ∫ ω, Y ω ∂μ := by
    rw [integral_expMeasure U (fun ω => Y ω * exp (-U ω)) hU_meas]
    congr 1
    ext ω
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  -- Next compute ∫ g log g dν
  have h_int_glogg : ∫ ω, (Y ω * exp (-U ω)) * log (Y ω * exp (-U ω)) ∂ν =
      ∫ ω, Y ω * log (Y ω) ∂μ - ∫ ω, U ω * Y ω ∂μ := by
    rw [integral_expMeasure U _ hU_meas]
    have h_eq : ∀ᵐ ω ∂μ, (Y ω * exp (-U ω)) * log (Y ω * exp (-U ω)) * exp (U ω) =
        Y ω * log (Y ω) - U ω * Y ω := by
      filter_upwards [hY_nn] with ω hY_nn_ω
      by_cases hY_zero : Y ω = 0
      · simp [hY_zero]
      · have hY_pos : 0 < Y ω := hY_nn_ω.lt_of_ne' hY_zero
        have hexp_cancel : exp (-U ω) * exp (U ω) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        rw [log_mul (ne_of_gt hY_pos) (ne_of_gt (exp_pos _)), log_exp]
        calc (Y ω * exp (-U ω)) * (log (Y ω) + -U ω) * exp (U ω)
            = Y ω * (exp (-U ω) * exp (U ω)) * (log (Y ω) - U ω) := by ring
          _ = Y ω * 1 * (log (Y ω) - U ω) := by rw [hexp_cancel]
          _ = Y ω * log (Y ω) - U ω * Y ω := by ring
    rw [integral_congr_ae h_eq, integral_sub hY_log_int hUY_int]
  rw [h_int_g, h_int_glogg]
  ring

/-!
## Lower Bound: Ent(Y) ≥ E[UY] (for real-valued U)
-/

/-- On a probability space, the integral of `U * Y` is bounded above by the entropy
of `Y` when `U` and `Y` are measurable, `Y` is almost everywhere nonnegative, and
`exp U` is integrable with integral one. The bound assumes integrability of `U * Y`
and `Y * log Y` under the original measure and of `g` and `g * log g` under the
exponential tilt, where `g = Y * exp (-U)`. -/
theorem entropy_ge_integral_mul [IsProbabilityMeasure μ]
    (U Y : Ω → ℝ) (hU_meas : Measurable U) (hY_meas : Measurable Y)
    (hU_exp_int : ∫ ω, exp (U ω) ∂μ = 1)
    (hU_exp_integrable : Integrable (fun ω => exp (U ω)) μ)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hUY_int : Integrable (fun ω => U ω * Y ω) μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ)
    (hg_int : Integrable (fun ω => Y ω * exp (-U ω)) (expMeasure μ U))
    (hglogg_int : Integrable (fun ω => (Y ω * exp (-U ω)) * log (Y ω * exp (-U ω)))
        (expMeasure μ U)) :
    ∫ ω, U ω * Y ω ∂μ ≤ entropy μ Y := by
  have hν_prob : IsProbabilityMeasure (expMeasure μ U) :=
    expMeasure_isProbabilityMeasure U hU_exp_int hU_exp_integrable
  have h_eq := entropy_sub_eq_entropy_expMeasure U Y hU_meas hY_meas hU_exp_int
    hY_nn hUY_int hY_log_int
  have hg_nn : 0 ≤ᵐ[expMeasure μ U] (fun ω => Y ω * exp (-U ω)) := by
    simp only [expMeasure, EventuallyLE, Pi.zero_apply]
    rw [ae_withDensity_iff hU_meas.exp.ennreal_ofReal]
    filter_upwards [hY_nn] with ω hω _
    exact mul_nonneg hω (le_of_lt (exp_pos _))
  have h_nonneg := entropy_nonneg hg_nn hg_int hglogg_int
  linarith [h_eq, h_nonneg]

/-!
## The Duality Set and Main Theorem
-/

/-- The real integrals of `u * Y` for measurable extended-real tests `U` of unit
exponential mass. The measurable real representative `u` agrees with `U` almost
everywhere on `{Y > 0}`, and the product `u * Y` is integrable. -/
def dualEntropySet (μ : Measure Ω) (Y : Ω → ℝ) : Set ℝ :=
  {x | ∃ U : Ω → EReal, Measurable U ∧
        expIntegralEReal μ U = 1 ∧
        -- The integral E[U * Y] is well-defined and equals x
        -- For simplicity, we require U to be real-valued a.e. where Y > 0
        (∃ u : Ω → ℝ, Measurable u ∧
          (∀ᵐ ω ∂μ, 0 < Y ω → U ω = (u ω : EReal)) ∧
          Integrable (fun ω => u ω * Y ω) μ ∧
          x = ∫ ω, u ω * Y ω ∂μ)}

/-- Alternative: simpler set using only real-valued U -/
def dualEntropySetReal (μ : Measure Ω) (Y : Ω → ℝ) : Set ℝ :=
  {x | ∃ U : Ω → ℝ, Measurable U ∧
        ∫ ω, exp (U ω) ∂μ = 1 ∧
        Integrable (fun ω => U ω * Y ω) μ ∧
        x = ∫ ω, U ω * Y ω ∂μ}

/-- The logarithmic test realizes the entropy of a measurable, almost everywhere
nonnegative `Y` in the dual set when `Y` has positive mean on a probability space
and both `Y` and `Y * log Y` are integrable. -/
lemma optimalU_in_dualEntropySet [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    entropy μ Y ∈ dualEntropySet μ Y := by
  let mean := ∫ ω, Y ω ∂μ
  let U_opt := optimalU Y mean
  -- Define the real-valued part: u(ω) = log(Y ω) - log(mean) when Y > 0, and 0 otherwise
  let u : Ω → ℝ := fun ω => if 0 < Y ω then log (Y ω) - log mean else 0
  refine ⟨U_opt, optimalU_measurable Y hY_meas mean, ?_, u, ?_, ?_, ?_, ?_⟩
  · -- E[e^{U_opt}] = 1
    exact expIntegralEReal_optimalU_eq_one Y hY_nn hY_int hY_mean_pos
  · -- u is measurable
    apply Measurable.ite
    · exact measurableSet_lt measurable_const hY_meas
    · exact hY_meas.log.sub measurable_const
    · exact measurable_const
  · -- U_opt = u where Y > 0
    filter_upwards with ω
    intro hY_pos
    show optimalU Y mean ω = ((if 0 < Y ω then log (Y ω) - log mean else 0) : ℝ)
    simp only [optimalU, ite_eq_left hY_pos]
  · -- u * Y is integrable
    have h_eq : (fun ω => u ω * Y ω) =ᵐ[μ] (optimalU_mul_Y_toReal Y mean) := by
      filter_upwards [hY_nn] with ω hY_nn_ω
      show (if 0 < Y ω then log (Y ω) - log mean else 0) * Y ω = optimalU_mul_Y_toReal Y mean ω
      simp only [optimalU_mul_Y_toReal]
      split_ifs with hY_pos
      · rfl
      · simp only [zero_mul]
    -- Show optimalU_mul_Y_toReal is integrable
    have h_eq2 : (fun ω => Y ω * log (Y ω) - log mean * Y ω) =ᵐ[μ] optimalU_mul_Y_toReal Y mean := by
      filter_upwards [hY_nn] with ω hY_nn_ω
      simp only [optimalU_mul_Y_toReal]
      split_ifs with hY_pos
      · ring
      · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    have h_int_toReal : Integrable (optimalU_mul_Y_toReal Y mean) μ :=
      Integrable.congr (hY_log_int.sub (hY_int.const_mul _)) h_eq2
    exact Integrable.congr h_int_toReal h_eq.symm
  · -- x = E[u * Y] = entropy
    have h_eq : ∀ᵐ ω ∂μ, u ω * Y ω = optimalU_mul_Y_toReal Y mean ω := by
      filter_upwards [hY_nn] with ω hY_nn_ω
      show (if 0 < Y ω then log (Y ω) - log mean else 0) * Y ω = optimalU_mul_Y_toReal Y mean ω
      simp only [optimalU_mul_Y_toReal]
      split_ifs with hY_pos
      · rfl
      · simp only [zero_mul]
    rw [integral_congr_ae h_eq]
    exact (integral_optimalU_mul_Y_eq_entropy Y hY_nn hY_int hY_log_int).symm

/-- The constant zero test realizes zero in the dual entropy set of any real function
on a probability space. -/
lemma zero_in_dualEntropySet_of_mean_zero [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) :
    (0 : ℝ) ∈ dualEntropySet μ Y := by
  -- Use U = 0 (constant function)
  refine ⟨fun _ => (0 : ℝ), measurable_const.coe_real_ereal, ?_, fun _ => 0, measurable_const, ?_, ?_, ?_⟩
  · -- E[e^0] = E[1] = 1
    simp only [expIntegralEReal, lintegral_const, MeasureTheory.measure_univ]
    simp only [EReal.coe_zero, EReal.exp_zero, one_mul]
  · -- U = u = 0 everywhere
    filter_upwards with ω _
    rfl
  · -- 0 * Y is integrable
    simp only [zero_mul]
    exact integrable_zero _ _ _
  · -- x = ∫ 0 * Y = 0
    simp only [zero_mul, integral_zero]

/-- The tilted measure using EReal-valued U.
    This is the measure e^U · μ where EReal.exp : EReal → ENNReal. -/
def expMeasureEReal (μ : Measure Ω) (U : Ω → EReal) : Measure Ω :=
  μ.withDensity (fun ω => (U ω).exp)

/-- When expIntegralEReal μ U = 1, the tilted measure is a probability measure. -/
lemma expMeasureEReal_isProbabilityMeasure [IsProbabilityMeasure μ]
    (U : Ω → EReal) (_hU_meas : Measurable U)
    (hU_int : expIntegralEReal μ U = 1) :
    IsProbabilityMeasure (expMeasureEReal μ U) := by
  constructor
  simp only [expMeasureEReal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hU_int

/-- The density (U ω).exp is a.e. finite when ∫⁻ (U ω).exp dμ < ∞ -/
lemma exp_density_ae_lt_top {U : Ω → EReal} (hU_meas : Measurable U)
    (hU_exp_int : expIntegralEReal μ U ≠ ⊤) :
    ∀ᵐ ω ∂μ, (U ω).exp < ⊤ := by
  have h_meas : Measurable fun ω => (U ω).exp := Measurable.ereal_exp hU_meas
  exact ae_lt_top h_meas hU_exp_int

/-- On a probability space, the entropy of an almost everywhere nonnegative `Y`
bounds the integral of `u * Y` if the measurable extended-real test `U` has unit
exponential mass and agrees almost everywhere with the measurable real test `u` on
`{Y > 0}`. The functions `Y`, `Y * log Y`, and `u * Y` must be integrable.
The difference is the entropy of `Y * exp (-u)` under the exponential tilt. -/
lemma entropy_nonneg_sub_integral_of_exp_constraint [IsProbabilityMeasure μ]
    {Y : Ω → ℝ}
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ)
    {U : Ω → EReal} (hU_meas : Measurable U)
    (hU_exp_int : expIntegralEReal μ U = 1)
    {u : Ω → ℝ} (_hu_meas : Measurable u)
    (hU_eq_u : ∀ᵐ ω ∂μ, 0 < Y ω → U ω = (u ω : EReal))
    (hUY_int : Integrable (fun ω => u ω * Y ω) μ) :
    0 ≤ entropy μ Y - ∫ ω, u ω * Y ω ∂μ := by
  -- The tilted measure ν = e^U · μ is a probability measure
  have hν_prob : IsProbabilityMeasure (expMeasureEReal μ U) :=
    expMeasureEReal_isProbabilityMeasure U hU_meas hU_exp_int

  -- Define g = Y · e^{-u} on {Y > 0}, 0 elsewhere
  let g : Ω → ℝ := fun ω => if 0 < Y ω then Y ω * exp (-u ω) else 0

  -- The density (U ω).exp is a.e. finite
  have hU_exp_ne_top : expIntegralEReal μ U ≠ ⊤ := by simp [hU_exp_int]
  have h_density_ae_fin : ∀ᵐ ω ∂μ, (U ω).exp < ⊤ := exp_density_ae_lt_top hU_meas hU_exp_ne_top
  have h_density_meas : Measurable (fun ω => (U ω).exp) := Measurable.ereal_exp hU_meas

  -- Step 1: g ≥ 0 a.e. under ν
  have hg_nn : 0 ≤ᵐ[expMeasureEReal μ U] g := by
    simp only [expMeasureEReal, EventuallyLE, Pi.zero_apply]
    rw [ae_withDensity_iff h_density_meas]
    filter_upwards with ω _
    simp only [g]
    split_ifs with hY_pos
    · exact mul_nonneg (le_of_lt hY_pos) (le_of_lt (exp_pos _))
    · exact le_refl 0

  -- Step 2: Compute E_ν[g] = E_μ[Y]
  -- We use: ∫ g dν = ∫ g · (U ω).exp.toReal dμ
  have h_int_g : ∫ ω, g ω ∂(expMeasureEReal μ U) = ∫ ω, Y ω ∂μ := by
    simp only [expMeasureEReal]
    rw [integral_withDensity_eq_integral_toReal_smul h_density_meas h_density_ae_fin]
    apply integral_congr_ae
    filter_upwards [hY_nn, hU_eq_u] with ω hY_nn_ω hU_eq_ω
    simp only [g, smul_eq_mul]
    split_ifs with hY_pos
    · -- Y ω > 0: g = Y * e^{-u}, density.toReal = e^u
      have hU_eq : U ω = (u ω : EReal) := hU_eq_ω hY_pos
      have h_exp_eq : (U ω).exp = ENNReal.ofReal (exp (u ω)) := by
        rw [hU_eq, EReal.exp_coe]
      rw [h_exp_eq, ENNReal.toReal_ofReal (le_of_lt (exp_pos _))]
      have h_cancel : exp (-u ω) * exp (u ω) = 1 := by
        rw [← exp_add, neg_add_cancel, exp_zero]
      calc exp (u ω) * (Y ω * exp (-u ω))
          = Y ω * (exp (-u ω) * exp (u ω)) := by ring
        _ = Y ω * 1 := by rw [h_cancel]
        _ = Y ω := by ring
    · -- Y ω ≤ 0: since Y ω ≥ 0, Y ω = 0
      have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
      simp [hY_zero]

  -- Step 3: Compute E_ν[g log g] = E_μ[Y log Y] - E_μ[uY]
  have h_int_glogg : ∫ ω, g ω * log (g ω) ∂(expMeasureEReal μ U) =
      ∫ ω, Y ω * log (Y ω) ∂μ - ∫ ω, u ω * Y ω ∂μ := by
    simp only [expMeasureEReal]
    rw [integral_withDensity_eq_integral_toReal_smul h_density_meas h_density_ae_fin]
    have h_eq : ∀ᵐ ω ∂μ, (U ω).exp.toReal • (g ω * log (g ω)) =
        Y ω * log (Y ω) - u ω * Y ω := by
      filter_upwards [hY_nn, hU_eq_u] with ω hY_nn_ω hU_eq_ω
      simp only [g, smul_eq_mul]
      split_ifs with hY_pos
      · -- Y ω > 0: g = Y * e^{-u}, log g = log Y - u
        have hU_eq : U ω = (u ω : EReal) := hU_eq_ω hY_pos
        have h_exp_eq : (U ω).exp = ENNReal.ofReal (exp (u ω)) := by
          rw [hU_eq, EReal.exp_coe]
        rw [h_exp_eq, ENNReal.toReal_ofReal (le_of_lt (exp_pos _))]
        have hlog_g : log (Y ω * exp (-u ω)) = log (Y ω) + log (exp (-u ω)) :=
          log_mul (ne_of_gt hY_pos) (ne_of_gt (exp_pos _))
        rw [hlog_g, log_exp]
        have h_cancel : exp (-u ω) * exp (u ω) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        calc exp (u ω) * (Y ω * exp (-u ω) * (log (Y ω) + -u ω))
            = Y ω * (exp (-u ω) * exp (u ω)) * (log (Y ω) - u ω) := by ring
          _ = Y ω * 1 * (log (Y ω) - u ω) := by rw [h_cancel]
          _ = Y ω * log (Y ω) - u ω * Y ω := by ring
      · -- Y ω ≤ 0: Y ω = 0
        have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    rw [integral_congr_ae h_eq, integral_sub hY_log_int hUY_int]

  -- Step 4: Show entropy of g under ν equals Ent(Y) - E[uY]
  have h_ent_eq : entropy (expMeasureEReal μ U) g = entropy μ Y - ∫ ω, u ω * Y ω ∂μ := by
    unfold entropy
    rw [h_int_g, h_int_glogg]
    ring

  -- Step 5: g is integrable under ν
  have hg_int : Integrable g (expMeasureEReal μ U) := by
    simp only [expMeasureEReal]
    rw [integrable_withDensity_iff_integrable_smul₀' h_density_meas.aemeasurable h_density_ae_fin]
    have h_eq : (fun ω => (U ω).exp.toReal • g ω) =ᵐ[μ] Y := by
      filter_upwards [hY_nn, hU_eq_u] with ω hY_nn_ω hU_eq_ω
      simp only [g, smul_eq_mul]
      split_ifs with hY_pos
      · have hU_eq : U ω = (u ω : EReal) := hU_eq_ω hY_pos
        have h_exp_eq : (U ω).exp = ENNReal.ofReal (exp (u ω)) := by
          rw [hU_eq, EReal.exp_coe]
        rw [h_exp_eq, ENNReal.toReal_ofReal (le_of_lt (exp_pos _))]
        have h_cancel : exp (-u ω) * exp (u ω) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        calc exp (u ω) * (Y ω * exp (-u ω))
            = Y ω * (exp (-u ω) * exp (u ω)) := by ring
          _ = Y ω * 1 := by rw [h_cancel]
          _ = Y ω := by ring
      · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    exact Integrable.congr hY_int h_eq.symm

  -- Step 6: g log g is integrable under ν
  have hglogg_int : Integrable (fun ω => g ω * log (g ω)) (expMeasureEReal μ U) := by
    simp only [expMeasureEReal]
    rw [integrable_withDensity_iff_integrable_smul₀' h_density_meas.aemeasurable h_density_ae_fin]
    have h_eq : (fun ω => (U ω).exp.toReal • (g ω * log (g ω))) =ᵐ[μ]
        (fun ω => Y ω * log (Y ω) - u ω * Y ω) := by
      filter_upwards [hY_nn, hU_eq_u] with ω hY_nn_ω hU_eq_ω
      simp only [g, smul_eq_mul]
      split_ifs with hY_pos
      · have hU_eq : U ω = (u ω : EReal) := hU_eq_ω hY_pos
        have h_exp_eq : (U ω).exp = ENNReal.ofReal (exp (u ω)) := by
          rw [hU_eq, EReal.exp_coe]
        rw [h_exp_eq, ENNReal.toReal_ofReal (le_of_lt (exp_pos _))]
        have hlog_g : log (Y ω * exp (-u ω)) = log (Y ω) + log (exp (-u ω)) :=
          log_mul (ne_of_gt hY_pos) (ne_of_gt (exp_pos _))
        rw [hlog_g, log_exp]
        have h_cancel : exp (-u ω) * exp (u ω) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        calc exp (u ω) * (Y ω * exp (-u ω) * (log (Y ω) + -u ω))
            = Y ω * (exp (-u ω) * exp (u ω)) * (log (Y ω) - u ω) := by ring
          _ = Y ω * 1 * (log (Y ω) - u ω) := by rw [h_cancel]
          _ = Y ω * log (Y ω) - u ω * Y ω := by ring
      · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    exact Integrable.congr (hY_log_int.sub hUY_int) h_eq.symm

  -- Step 7: Apply entropy_nonneg to get Ent_ν[g] ≥ 0
  have h_nonneg := @entropy_nonneg _ _ (expMeasureEReal μ U) hν_prob g hg_nn hg_int hglogg_int

  -- Conclude: Ent_μ[Y] - E_μ[uY] = Ent_ν[g] ≥ 0
  linarith [h_nonneg, h_ent_eq]

/-- For a measurable, almost everywhere nonnegative `Y` on a probability space,
    every admissible dual value is at most its entropy if `Y` and `Y * log Y` are integrable.
    This follows from the identity Ent(Y) - E[UY] = Ent_{e^U·P}[Y·e^{-U}] ≥ 0.

    The mathematical proof uses the key identity:
    - Define tilted measure ν = e^U · μ (probability measure since E[e^U] = 1)
    - Define g = Y · e^{-u} on {Y > 0}, g = 0 on {Y = 0}
    - Then E_ν[g] = E_μ[Y] and E_ν[g log g] = E_μ[Y log Y] - E_μ[uY]
    - Hence Ent_ν[g] = Ent_μ[Y] - E_μ[uY]
    - By entropy_nonneg, Ent_ν[g] ≥ 0, giving E_μ[uY] ≤ Ent_μ[Y]
-/
lemma dualEntropySet_le_entropy [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (_hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ)
    (x : ℝ) (hx : x ∈ dualEntropySet μ Y) :
    x ≤ entropy μ Y := by
  obtain ⟨_U, _hU_meas, _hU_exp_int, u, _hu_meas, _hU_eq_u, _hUY_int, hx_eq⟩ := hx
  rw [hx_eq]

  -- The bound follows from the entropy duality identity.
  -- The key steps are:
  -- 1. E[e^U] = 1 where U = u on {Y > 0}
  -- 2. Ent(Y) - E[uY] = Ent_ν[g] ≥ 0 (entropy under tilted measure)

  have h_key : entropy μ Y - ∫ ω, u ω * Y ω ∂μ ≥ 0 := by
    by_cases hY_zero : ∫ ω, Y ω ∂μ = 0
    · -- If E[Y] = 0, then Y = 0 a.e., so both entropy and ∫ uY are 0
      have hY_ae_zero : Y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hY_nn hY_int).mp hY_zero
      have h_ent_zero : entropy μ Y = 0 := entropy_eq_zero_of_mean_zero Y hY_nn hY_int hY_zero
      have h_uY_zero : ∫ ω, u ω * Y ω ∂μ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hY_ae_zero] with ω hω
        simp [hω]
      simp [h_ent_zero, h_uY_zero]
    · -- If E[Y] > 0, use the variational bound
      exact entropy_nonneg_sub_integral_of_exp_constraint hY_nn hY_int hY_log_int
        _hU_meas _hU_exp_int _hu_meas _hU_eq_u _hUY_int

  linarith

/-- The entropy of a measurable, almost everywhere nonnegative function `Y` on a
probability space is the greatest admissible dual value when `Y` and `Y * log Y`
are integrable. The logarithmic test attains it at positive mean, and the zero test
attains it at zero mean. -/
theorem entropy_isGreatest_dualEntropySet [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    IsGreatest (dualEntropySet μ Y) (entropy μ Y) := by
  refine ⟨?_, ?_⟩
  · by_cases hY_mean : ∫ ω, Y ω ∂μ = 0
    · rw [entropy_eq_zero_of_mean_zero Y hY_nn hY_int hY_mean]
      exact zero_in_dualEntropySet_of_mean_zero Y
    · have hY_mean_pos : 0 < ∫ ω, Y ω ∂μ :=
        (integral_nonneg_of_ae hY_nn).lt_of_ne' hY_mean
      exact optimalU_in_dualEntropySet Y hY_meas hY_nn hY_int hY_mean_pos hY_log_int
  · intro x hx
    exact dualEntropySet_le_entropy Y hY_meas hY_nn hY_int hY_log_int x hx

/-- On a probability space, the entropy of a measurable, almost everywhere nonnegative
function `Y` equals the real supremum of its admissible dual values when `Y` and
`Y * log Y` are integrable. -/
theorem entropy_duality [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    entropy μ Y = sSup (dualEntropySet μ Y) :=
  (entropy_isGreatest_dualEntropySet Y hY_meas hY_nn hY_int hY_log_int).csSup_eq.symm

/-! ## Entropy duality for normalized density tests -/

open Classical in
/-- The extended-real score of a normalized density test `T` against `Y`.
If `T` is positive almost everywhere on `{Y > 0}`, the score is the real
Bochner integral of `Y * (log T - log (∫ T dμ))` coerced to `EReal`.
The Bochner integral is zero for a nonintegrable integrand. If almost-everywhere
support positivity fails, the score is `⊥`, reflecting the convention
`ENNReal.log 0 = ⊥`. -/
def integralYLogT (μ : Measure Ω) (Y T : Ω → ℝ) : EReal :=
  if ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω then
    ((∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ) : ℝ)
  else ⊥

/-- If `T` is positive almost everywhere on `{Y > 0}`, the score is the
normalized logarithmic Bochner integral coerced to `EReal`. -/
lemma integralYLogT_of_pos_on_Y (Y T : Ω → ℝ)
    (hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω) :
    integralYLogT μ Y T =
      ((∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ) : ℝ) := by
  simp only [integralYLogT, ite_eq_left hT_pos_on_Y]

/-- The score is `⊥` if almost-everywhere positivity of `T` on `{Y > 0}` fails. -/
lemma integralYLogT_eq_bot (Y T : Ω → ℝ)
    (hT_not_pos : ¬∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω) :
    integralYLogT μ Y T = ⊥ := by
  simp only [integralYLogT, ite_eq_right hT_not_pos]

/-- The extended-real scores of measurable, almost everywhere nonnegative,
integrable tests `T` with positive mean. Each score is the normalized logarithmic
pairing with `Y` as defined by `integralYLogT`, including `⊥` for a test that
fails almost-everywhere support positivity. -/
def dualEntropySetT (μ : Measure Ω) (Y : Ω → ℝ) : Set EReal :=
  {x | ∃ T : Ω → ℝ,
        Measurable T ∧
        (0 ≤ᵐ[μ] T) ∧
        Integrable T μ ∧
        (0 < ∫ ω, T ω ∂μ) ∧
        x = integralYLogT μ Y T}

/-- The density-test value set contains `⊥` if an admissible test fails
almost-everywhere positivity on `{Y > 0}`. -/
lemma bot_mem_dualEntropySetT_of_exists [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (h_exists : ∃ T : Ω → ℝ, Measurable T ∧ (0 ≤ᵐ[μ] T) ∧ Integrable T μ ∧
                (0 < ∫ ω, T ω ∂μ) ∧ ¬∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω) :
    ⊥ ∈ dualEntropySetT μ Y := by
  obtain ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, hT_not_pos⟩ := h_exists
  refine ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, ?_⟩
  rw [integralYLogT_eq_bot Y T hT_not_pos]

/-- For an admissible density test `T` that is positive almost everywhere on
`{Y > 0}`, its integrable normalized logarithmic pairing with an almost everywhere
nonnegative `Y` belongs to the exponential dual set. -/
lemma T_value_in_dualEntropySet [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_nn : 0 ≤ᵐ[μ] Y)
    (T : Ω → ℝ) (hT_meas : Measurable T) (hT_nn : 0 ≤ᵐ[μ] T)
    (hT_int : Integrable T μ) (hT_mean_pos : 0 < ∫ ω, T ω ∂μ)
    (hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω)
    (hYlogT_int : Integrable (fun ω => Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ))) μ) :
    ∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ ∈ dualEntropySet μ Y := by
  let mean := ∫ ω, T ω ∂μ
  let u : Ω → ℝ := fun ω => if 0 < T ω then Real.log (T ω) - Real.log mean else 0
  have h_eq : (fun ω => u ω * Y ω) =ᵐ[μ]
      (fun ω => Y ω * (Real.log (T ω) - Real.log mean)) := by
    filter_upwards [hY_nn, hT_pos_on_Y] with ω hY_nn_ω hT_pos_ω
    by_cases hY_pos : 0 < Y ω
    · simp only [u, ite_eq_left (hT_pos_ω hY_pos), mul_comm]
    · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
      simp [hY_zero]
  refine ⟨optimalU T mean, optimalU_measurable T hT_meas mean,
    expIntegralEReal_optimalU_eq_one T hT_nn hT_int hT_mean_pos, u, ?_, ?_,
    hYlogT_int.congr h_eq.symm, ?_⟩
  · exact (hT_meas.log.sub measurable_const).ite
      (measurableSet_lt measurable_const hT_meas) measurable_const
  · filter_upwards [hT_pos_on_Y] with ω hT_pos_ω hY_pos
    simp only [optimalU, u, ite_eq_left (hT_pos_ω hY_pos)]
  · exact (integral_congr_ae h_eq).symm

/-- A measurable, almost everywhere nonnegative `Y` of positive mean attains
its entropy in the density-test value set by taking `T = Y`, provided `Y` and
`Y * log Y` are integrable. -/
lemma entropy_mem_dualEntropySetT [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    (entropy μ Y : EReal) ∈ dualEntropySetT μ Y := by
  -- Take T = Y
  refine ⟨Y, hY_meas, hY_nn, hY_int, hY_mean_pos, ?_⟩
  -- Y > 0 on {Y > 0} trivially
  have hY_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < Y ω := Eventually.of_forall (fun _ h => h)
  rw [integralYLogT_of_pos_on_Y Y Y hY_pos_on_Y]
  -- The integral equals entropy
  unfold entropy
  -- Show ∫ Y(log Y - log E[Y]) = ∫ Y log Y - E[Y] log E[Y]
  have h_eq : ∀ᵐ ω ∂μ, Y ω * (Real.log (Y ω) - Real.log (∫ ω', Y ω' ∂μ)) =
      Y ω * Real.log (Y ω) - Real.log (∫ ω', Y ω' ∂μ) * Y ω := by
    filter_upwards with ω
    ring
  have h_const_int : Integrable (fun ω => Real.log (∫ ω', Y ω' ∂μ) * Y ω) μ :=
    hY_int.const_mul _
  have h_integral : ∫ ω, Y ω * (Real.log (Y ω) - Real.log (∫ ω', Y ω' ∂μ)) ∂μ =
      ∫ ω, Y ω * Real.log (Y ω) ∂μ - (∫ ω, Y ω ∂μ) * Real.log (∫ ω', Y ω' ∂μ) := by
    rw [integral_congr_ae h_eq]
    rw [integral_sub hY_log_int h_const_int]
    have h_const : ∫ ω, Real.log (∫ ω', Y ω' ∂μ) * Y ω ∂μ = Real.log (∫ ω', Y ω' ∂μ) * ∫ ω, Y ω ∂μ := by
      rw [← integral_const_mul]
    rw [h_const]
    ring
  rw [h_integral]

/-- Every density-test score of a measurable, almost everywhere nonnegative
`Y` on a probability space is at most its entropy when `Y` and `Y * log Y`
are integrable. -/
lemma dualEntropySetT_le_entropy [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ)
    (x : EReal) (hx : x ∈ dualEntropySetT μ Y) :
    x ≤ (entropy μ Y : EReal) := by
  obtain ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, hx_eq⟩ := hx
  by_cases hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω
  · -- T > 0 on {Y > 0}, so the value is a real integral
    rw [integralYLogT_of_pos_on_Y Y T hT_pos_on_Y] at hx_eq
    rw [hx_eq]
    -- Case split on integrability of the integrand
    let f := fun ω => Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ))
    by_cases hf_int : Integrable f μ
    · -- If integrable, use correspondence with dualEntropySet
      have h_in_set := T_value_in_dualEntropySet Y hY_nn T hT_meas hT_nn
        hT_int hT_mean_pos hT_pos_on_Y hf_int
      have h_le := dualEntropySet_le_entropy Y hY_meas hY_nn hY_int hY_log_int
        (∫ ω, f ω ∂μ) h_in_set
      exact EReal.coe_le_coe_iff.mpr h_le
    · -- If not integrable, Mathlib integral returns 0
      have h_int_zero : ∫ ω, f ω ∂μ = 0 := integral_undef hf_int
      rw [h_int_zero]
      simp only [EReal.coe_zero]
      -- 0 ≤ entropy by entropy_nonneg
      exact EReal.coe_nonneg.mpr (entropy_nonneg hY_nn hY_int hY_log_int)
  · -- The score is ⊥ when almost-everywhere support positivity fails.
    rw [integralYLogT_eq_bot Y T hT_pos_on_Y] at hx_eq
    rw [hx_eq]
    exact bot_le

/-- The density-test value set is nonempty for a measurable, almost everywhere
nonnegative `Y` of positive mean with `Y` and `Y * log Y` integrable. -/
lemma dualEntropySetT_nonempty [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    (dualEntropySetT μ Y).Nonempty :=
  ⟨(entropy μ Y : EReal), entropy_mem_dualEntropySetT Y hY_meas hY_nn hY_int hY_mean_pos hY_log_int⟩

/-- The density-test value set of a measurable, almost everywhere nonnegative
`Y` on a probability space is bounded above by its entropy when `Y` and
`Y * log Y` are integrable. -/
lemma dualEntropySetT_bddAbove [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    BddAbove (dualEntropySetT μ Y) :=
  ⟨(entropy μ Y : EReal), fun _ hx =>
    dualEntropySetT_le_entropy Y hY_meas hY_nn hY_int hY_log_int _ hx⟩

/-- The entropy of a measurable, almost everywhere nonnegative `Y` on a
probability space equals the extended-real supremum of its normalized
density-test scores when `Y` and `Y * log Y` are integrable.
The test `T = Y` attains the supremum at positive mean, and `T = 1` attains
it at zero mean. -/
theorem entropy_duality_T [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    (entropy μ Y : EReal) = sSup (dualEntropySetT μ Y) := by
  refine le_antisymm ?_ (sSup_le (dualEntropySetT_le_entropy Y hY_meas hY_nn hY_int hY_log_int))
  by_cases hY_mean : ∫ ω, Y ω ∂μ = 0
  · rw [entropy_eq_zero_of_mean_zero Y hY_nn hY_int hY_mean, EReal.coe_zero]
    apply le_sSup
    have h1_int : ∫ ω, (1 : ℝ) ∂μ = 1 := by simp [integral_const, probReal_univ]
    refine ⟨fun _ => 1, measurable_const, Eventually.of_forall (fun _ => zero_le_one),
      integrable_const 1, ?_, ?_⟩
    · rw [h1_int]
      exact zero_lt_one
    · rw [integralYLogT_of_pos_on_Y Y (fun _ => 1)
        (Eventually.of_forall (fun _ _ => one_pos))]
      simp [h1_int]
  · have hY_mean_pos : 0 < ∫ ω, Y ω ∂μ :=
      (integral_nonneg_of_ae hY_nn).lt_of_ne' hY_mean
    exact le_sSup (entropy_mem_dualEntropySetT Y hY_meas hY_nn hY_int hY_mean_pos hY_log_int)

/-- On a probability space, the entropy of a measurable, almost everywhere
nonnegative `Y` with `Y` and `Y * log Y` integrable bounds the extended-real
score of every measurable, almost everywhere nonnegative, integrable test
`T` of positive mean. -/
theorem entropy_ge_integral_log [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ)
    (T : Ω → ℝ) (hT_meas : Measurable T)
    (hT_nn : 0 ≤ᵐ[μ] T)
    (hT_int : Integrable T μ)
    (hT_mean_pos : 0 < ∫ ω, T ω ∂μ) :
    integralYLogT μ Y T ≤ (entropy μ Y : EReal) :=
  dualEntropySetT_le_entropy Y hY_meas hY_nn hY_int hY_log_int
    (integralYLogT μ Y T) ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, rfl⟩

/-- The real Gibbs inequality bounds the normalized logarithmic Bochner
integral by entropy. On a probability space, `Y` is measurable and almost
everywhere nonnegative, with `Y` and `Y * log Y` integrable. The test `T` is
measurable, almost everywhere nonnegative and integrable, with positive mean
and `T > 0` almost everywhere on `{Y > 0}`.

Support positivity is essential with the convention `Real.log 0 = 0`. On
the uniform two-point probability space, `Y = 1` has zero entropy, while the
test with values `0` and `2` gives the real pairing `log 2 / 2 > 0`.
The real bound applies to conditional expectation tests in entropy
subadditivity when the support-positivity hypothesis holds. -/
theorem entropy_ge_integral_log_real [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ)
    (T : Ω → ℝ) (hT_meas : Measurable T)
    (hT_nn : 0 ≤ᵐ[μ] T)
    (hT_int : Integrable T μ)
    (hT_mean_pos : 0 < ∫ ω, T ω ∂μ)
    (hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω) :
    (∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ) ≤ entropy μ Y := by
  -- When T > 0 on {Y > 0}, integralYLogT equals the Bochner integral
  have h_eq := integralYLogT_of_pos_on_Y Y T hT_pos_on_Y
  have h_le := entropy_ge_integral_log Y hY_meas hY_nn hY_int hY_log_int
    T hT_meas hT_nn hT_int hT_mean_pos
  rw [h_eq] at h_le
  exact EReal.coe_le_coe_iff.mp h_le

end LogSobolev

end
