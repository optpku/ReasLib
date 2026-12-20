/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.CharacteristicFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Power-exponential characteristic functions

The complex-valued function `t ↦ exp (-|t|^α)` takes the value one at
zero for positive `α`. When `α > 2`, it cannot be the characteristic
function of a real probability measure. At a suitable frequency, doubling
the argument increases the defect of the real part from one by more than
a factor of four, violating the characteristic-function doubling bound.
-/

public section

namespace MeasureTheory

/-- The complex-valued power-exponential function `t ↦ exp (-|t|^α)` for a real exponent `α`. -/
@[expose] noncomputable def expNegAbsRpow (α : ℝ) : ℝ → ℂ :=
  fun t ↦ Complex.exp (-(Real.rpow |t| α))

-- Proof sketch: evaluate the defining formula for `expNegAbsRpow` at `t = 0`, use `|0| = 0`,
-- `Real.zero_rpow` for positive exponent, and `Complex.exp_zero`.
/-- The function `expNegAbsRpow` is normalized at the origin when `α` is positive. -/
theorem expNegAbsRpow_zero (α : ℝ) (hα : 0 < α) :
    expNegAbsRpow α 0 = 1 := by
  -- Evaluate the defining expression at `0` and collapse the real power term.
  simp [expNegAbsRpow, Real.zero_rpow hα.ne']

/-- The real part of `expNegAbsRpow α t` is the real exponential
`exp (-|t|^α)`. -/
lemma re_expNegAbsRpow (α t : ℝ) :
    Complex.re (expNegAbsRpow α t) = Real.exp (-(Real.rpow |t| α)) := by
  -- The exponent is real, so taking the real part just removes the complex coercion.
  simpa [expNegAbsRpow] using Complex.exp_ofReal_re (-(Real.rpow |t| α))

/-- For `α > 2`, there is a frequency at which doubling multiplies the real-part defect
of the power-exponential function from one by more than four. -/
private lemma exists_expNegAbsRpow_doubling_violation (α : ℝ) (hα : 2 < α) :
    ∃ t : ℝ, 4 * (1 - Complex.re (expNegAbsRpow α t)) <
      1 - Complex.re (expNegAbsRpow α (2 * t)) := by
  have hα0 : 0 < α := by linarith
  let c : ℝ := Real.rpow 2 α
  have hc : 4 < c := by
    change 4 < (2 : ℝ) ^ α
    simpa only [Real.rpow_two, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
      Real.rpow_lt_rpow_of_exponent_lt (show 1 < (2 : ℝ) by norm_num) hα
  have hc0 : 0 < c := by linarith
  let u : ℝ := (c - 4) / (2 * c ^ 2)
  have hu : 0 < u := by
    have hc4 : 0 < c - 4 := by linarith
    dsimp [u]
    positivity
  let t : ℝ := u ^ (α⁻¹ : ℝ)
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_rpow : Real.rpow t α = u := by
    -- The choice `t = u^(1/α)` turns `|t|^α` back into the small parameter `u`.
    simpa [t] using Real.rpow_inv_rpow hu.le hα0.ne'
  have habs_t_pow : Real.rpow |t| α = u := by
    rw [abs_of_nonneg ht_nonneg]
    exact ht_rpow
  have habs_two_t_pow : Real.rpow |2 * t| α = c * u := by
    have htwo_nonneg : 0 ≤ (2 : ℝ) := by positivity
    calc
      Real.rpow |2 * t| α = Real.rpow (2 * t) α := by
        rw [abs_of_nonneg (mul_nonneg htwo_nonneg ht_nonneg)]
      _ = Real.rpow 2 α * Real.rpow t α := Real.mul_rpow htwo_nonneg ht_nonneg
      _ = c * u := by
        rw [ht_rpow]
  have hscale : c ^ 2 * u = (c - 4) / 2 := by
    dsimp [u]
    field_simp [hc0.ne']
  have hcu_nonneg : 0 ≤ c * u := mul_nonneg hc0.le hu.le
  have hcu_le : c * u ≤ 1 := by
    -- This explicit `u` keeps the large-frequency defect within the radius where the quadratic
    -- lower bound for the exponential remainder is valid.
    apply (mul_le_mul_iff_right₀ hc0).mp
    nlinarith only [hscale, hc0]
  have hUpper : 1 - Real.exp (-u) ≤ u := by
    linarith [Real.one_sub_le_exp_neg u]
  have hLower :
      c * u - (c * u) ^ 2 ≤ 1 - Real.exp (-(c * u)) := by
    -- The second-order remainder estimate supplies the lower bound at frequency `2 * t`.
    have hApprox : |Real.exp (-(c * u)) - 1 + c * u| ≤ (-(c * u)) ^ 2 := by
      have hAbs : |-(c * u)| ≤ 1 := by
        simpa [abs_of_nonneg hcu_nonneg] using hcu_le
      simpa only [sub_neg_eq_add] using Real.abs_exp_sub_one_sub_id_le hAbs
    have hRight := (abs_le.mp hApprox).2
    nlinarith
  have hGap : 4 * u < c * u - (c * u) ^ 2 := by
    -- The chosen `u` makes the defect ratio exceed `4`.
    have hpositive : 0 < u * ((c - 4) / 2) := mul_pos hu (by linarith)
    calc
      4 * u < 4 * u + u * ((c - 4) / 2) := by linarith
      _ = c * u - (c * u) ^ 2 := by linear_combination u * hscale
  refine ⟨t, ?_⟩
  rw [re_expNegAbsRpow, re_expNegAbsRpow]
  rw [habs_t_pow, habs_two_t_pow]
  have hUpper4 : 4 * (1 - Real.exp (-u)) ≤ 4 * u := by
    gcongr
  linarith

/-- For `α > 2`, the function `φ_α(t) = exp (-|t|^α)` is not the characteristic
function of a probability measure on `ℝ`. -/
theorem not_exists_probabilityMeasure_charFun_eq_expNegAbsRpow (α : ℝ) (hα : 2 < α) :
    ¬ ∃ μ : ProbabilityMeasure ℝ, charFun (μ : Measure ℝ) = expNegAbsRpow α := by
  rintro ⟨μ, hμ⟩
  obtain ⟨t, ht⟩ := exists_expNegAbsRpow_doubling_violation α hα
  have hdouble :
      1 - Complex.re (charFun (μ : Measure ℝ) (2 * t)) ≤
        4 * (1 - Complex.re (charFun (μ : Measure ℝ) t)) := by
    simpa only [smul_eq_mul] using
      Measure.one_sub_re_charFun_two_smul_le_four_mul (μ := (μ : Measure ℝ)) t
  rw [show charFun (μ : Measure ℝ) (2 * t) = expNegAbsRpow α (2 * t) from congrFun hμ (2 * t),
    show charFun (μ : Measure ℝ) t = expNegAbsRpow α t from congrFun hμ t] at hdouble
  exact not_lt_of_ge hdouble ht

end MeasureTheory
