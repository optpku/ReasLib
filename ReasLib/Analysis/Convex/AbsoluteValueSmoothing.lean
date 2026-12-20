/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.CoordinatewiseMaxSmoothing
public import ReasLib.Optimization.Proximal.NormHuber
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth approximations of absolute value

The square-root, shifted log-sum-exp, and Huber smoothings of absolute value have
gradient Lipschitz constant `1 / μ` for `μ > 0`. Their uniform error bounds are
`μ`, `μ log 2`, and `μ / 2`, respectively. The shifted log-sum-exp is
`μ log (cosh (x / μ))`, with derivative `tanh (x / μ)`. Lower bounds on the
admissible errors show that the Huber smoothing attains the least uniform error
at the stated smoothness among these three constructions.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

public section

noncomputable section

open ReasLib.Analysis.Convex.CoordinatewiseMaxSmoothing

namespace ReasLib.Analysis.Convex.AbsoluteValueSmoothing

/-- The two-term shifted log-sum-exp smoothing
`x ↦ μ log (e^{x / μ} + e^{-x / μ}) - μ log 2` of the absolute value. -/
@[expose] def absolute_value_log_sum_exp_smoothing (μ : PosReal) : ℝ → ℝ :=
  fun x ↦ ReasLib.Analysis.Convex.CoordinatewiseMaxSmoothing.shifted_log_sum_exp_smoothing μ
    (WithLp.toLp 2 ![x, -x] : EuclideanSpace ℝ (Fin 2))

/-- Evaluating the scalar smoothing at `x` gives the two-exponential log-sum-exp formula
with shift `μ log 2`. -/
@[simp] theorem absolute_value_log_sum_exp_smoothing_apply (μ : PosReal) (x : ℝ) :
    absolute_value_log_sum_exp_smoothing μ x =
      (μ : ℝ) * Real.log (Real.exp (x / (μ : ℝ)) + Real.exp (-x / (μ : ℝ))) -
        (μ : ℝ) * Real.log 2 := by
  simp [absolute_value_log_sum_exp_smoothing, Fin.sum_univ_two]

/-- The shifted two-term log-sum-exp smoothing equals `μ log (cosh (x / μ))` at `x`. -/
lemma absolute_value_log_sum_exp_smoothing_eq_mul_log_cosh
    (μ : PosReal) (x : ℝ) :
    absolute_value_log_sum_exp_smoothing μ x =
      (μ : ℝ) * Real.log (Real.cosh (x / (μ : ℝ))) := by
  -- Rewrite the two exponentials as `2 * cosh`, then cancel the `log 2` shift.
  rw [absolute_value_log_sum_exp_smoothing_apply]
  have hcosh :
      Real.exp (x / (μ : ℝ)) + Real.exp (-x / (μ : ℝ)) =
        2 * Real.cosh (x / (μ : ℝ)) := by
    rw [Real.cosh_eq]
    ring
  rw [hcosh, Real.log_mul (by norm_num) (Real.cosh_pos _).ne']
  ring

/-- The shifted two-term log-sum-exp smoothing has derivative `tanh (x / μ)` at `x`. -/
lemma absolute_value_log_sum_exp_smoothing_hasDerivAt
    (μ : PosReal) (x : ℝ) :
    HasDerivAt
      (absolute_value_log_sum_exp_smoothing μ)
      (Real.tanh (x / (μ : ℝ)))
      x := by
  -- Differentiate the `μ log(cosh (x / μ))` representation.
  have harg :
      HasDerivAt
        (fun y : ℝ ↦ y / (μ : ℝ))
        ((μ : ℝ)⁻¹)
        x := by
    simpa [one_div] using (hasDerivAt_id x).div_const (μ : ℝ)
  have hlog :
      HasDerivAt
        (fun y : ℝ ↦ Real.log (Real.cosh (y / (μ : ℝ))))
        ((Real.sinh (x / (μ : ℝ)) * (μ : ℝ)⁻¹) / Real.cosh (x / (μ : ℝ)))
        x := by
    -- The inner `cosh` term stays positive, so the logarithm rule applies globally.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (harg.cosh.log (Real.cosh_pos _).ne')
  have hmul :
      HasDerivAt
        (fun y : ℝ ↦ (μ : ℝ) * Real.log (Real.cosh (y / (μ : ℝ))))
        ((μ : ℝ) * (((Real.sinh (x / (μ : ℝ)) * (μ : ℝ)⁻¹) / Real.cosh (x / (μ : ℝ)))))
        x := by
    exact hlog.const_mul (μ : ℝ)
  have hfun :
      absolute_value_log_sum_exp_smoothing μ =
        fun y : ℝ ↦ (μ : ℝ) * Real.log (Real.cosh (y / (μ : ℝ))) := by
    funext y
    exact absolute_value_log_sum_exp_smoothing_eq_mul_log_cosh μ y
  rw [hfun]
  convert hmul using 1
  simp [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv, (PosReal.coe_pos μ).ne',
    mul_left_comm, mul_comm]

/-- The ordinary derivative of the shifted two-term log-sum-exp smoothing at `x` is
`tanh (x / μ)`. -/
lemma absolute_value_log_sum_exp_smoothing_deriv_eq
    (μ : PosReal) (x : ℝ) :
    deriv (absolute_value_log_sum_exp_smoothing μ) x =
      Real.tanh (x / (μ : ℝ)) := by
  -- Read off the derivative from the previously established `HasDerivAt` formula.
  exact (absolute_value_log_sum_exp_smoothing_hasDerivAt μ x).deriv

/-- The derivative of the shifted two-term log-sum-exp smoothing has derivative
`μ⁻¹ / cosh (x / μ)^2` at `x`. -/
lemma absolute_value_log_sum_exp_smoothing_deriv_hasDerivAt
    (μ : PosReal) (x : ℝ) :
    HasDerivAt
      (deriv (absolute_value_log_sum_exp_smoothing μ))
      ((μ : ℝ)⁻¹ / Real.cosh (x / (μ : ℝ)) ^ (2 : ℕ))
      x := by
  -- Differentiate `tanh (x / μ)` through the quotient `sinh / cosh`.
  have harg :
      HasDerivAt
        (fun y : ℝ ↦ y / (μ : ℝ))
        ((μ : ℝ)⁻¹)
        x := by
    simpa [one_div] using (hasDerivAt_id x).div_const (μ : ℝ)
  have hsinh :
      HasDerivAt
        (fun y : ℝ ↦ Real.sinh (y / (μ : ℝ)))
        (Real.cosh (x / (μ : ℝ)) * (μ : ℝ)⁻¹)
        x :=
    harg.sinh
  have hcosh :
      HasDerivAt
        (fun y : ℝ ↦ Real.cosh (y / (μ : ℝ)))
        (Real.sinh (x / (μ : ℝ)) * (μ : ℝ)⁻¹)
        x :=
    harg.cosh
  have hquot :
      HasDerivAt
        (fun y : ℝ ↦ Real.sinh (y / (μ : ℝ)) / Real.cosh (y / (μ : ℝ)))
        (((Real.cosh (x / (μ : ℝ)) * (μ : ℝ)⁻¹) * Real.cosh (x / (μ : ℝ)) -
            Real.sinh (x / (μ : ℝ)) * (Real.sinh (x / (μ : ℝ)) * (μ : ℝ)⁻¹)) /
          Real.cosh (x / (μ : ℝ)) ^ (2 : ℕ))
        x := by
    exact hsinh.div hcosh (Real.cosh_pos _).ne'
  have hfun :
      deriv (absolute_value_log_sum_exp_smoothing μ) =
        fun y : ℝ ↦ Real.sinh (y / (μ : ℝ)) / Real.cosh (y / (μ : ℝ)) := by
    funext y
    rw [absolute_value_log_sum_exp_smoothing_deriv_eq, Real.tanh_eq_sinh_div_cosh]
  rw [hfun]
  convert hquot using 1
  field_simp [pow_two, Real.cosh_sq_sub_sinh_sq, (PosReal.coe_pos μ).ne']
  simpa using (Real.cosh_sq_sub_sinh_sq (x / (μ : ℝ))).symm

/-- The second derivative of the shifted two-term log-sum-exp smoothing at `x` is
`μ⁻¹ / cosh (x / μ)^2`. -/
lemma absolute_value_log_sum_exp_smoothing_second_deriv_eq
    (μ : PosReal) (x : ℝ) :
    deriv (deriv (absolute_value_log_sum_exp_smoothing μ)) x =
      (μ : ℝ)⁻¹ / Real.cosh (x / (μ : ℝ)) ^ (2 : ℕ) := by
  -- Read off the second derivative from the `HasDerivAt` computation of the first derivative.
  exact (absolute_value_log_sum_exp_smoothing_deriv_hasDerivAt μ x).deriv

/-- For a smooth approximation to absolute value by the shifted two-term log-sum-exp, the
error coefficient `β` dominates the scaled gap at `x = μ t` for every `t ≥ 0`. -/
lemma absolute_value_log_sum_exp_beta_lower_at_scale
    {μ α β : PosReal}
    (happrox :
      IsSmoothApproximation
        (abs : ℝ → ℝ)
        (absolute_value_log_sum_exp_smoothing μ)
        α
        β
        μ)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.log 2 - Real.log (1 + Real.exp (-2 * t)) ≤ (β : ℝ) := by
  -- Evaluate the upper approximation inequality at the nonnegative point `x = μ t`.
  have hμ_pos : 0 < (μ : ℝ) := PosReal.coe_pos μ
  have hμ_ne : (μ : ℝ) ≠ 0 := hμ_pos.ne'
  have hupper := happrox.upper_le ((μ : ℝ) * t)
  have habs : abs ((μ : ℝ) * t) = (μ : ℝ) * t := by
    rw [abs_of_nonneg]
    positivity
  have hdiv : ((μ : ℝ) * t) / (μ : ℝ) = t := by
    field_simp [hμ_ne]
  have hnegdiv : -(((μ : ℝ) * t) / (μ : ℝ)) = -t := by
    rw [hdiv]
  have hneg_num_div : (-( (μ : ℝ) * t)) / (μ : ℝ) = -t := by
    field_simp [hμ_ne]
  have hlog_split :
      Real.log (Real.exp t + Real.exp (-t)) =
        t + Real.log (1 + Real.exp (-2 * t)) := by
    have hfact :
        Real.exp t * (1 + Real.exp (-2 * t)) =
          Real.exp t + Real.exp (-t) := by
      calc
        Real.exp t * (1 + Real.exp (-2 * t))
            = Real.exp t + Real.exp t * Real.exp (-2 * t) := by ring
        _ = Real.exp t + Real.exp (t + (-2 * t)) := by rw [Real.exp_add]
        _ = Real.exp t + Real.exp (-t) := by congr 1; ring
    rw [← hfact, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rw [habs, absolute_value_log_sum_exp_smoothing_apply, hdiv, hneg_num_div, hlog_split] at hupper
  have hscaled :
      (μ : ℝ) * t ≤
        (μ : ℝ) * (t + Real.log (1 + Real.exp (-2 * t)) - Real.log 2 + (β : ℝ)) := by
    simpa [sub_eq_add_neg, mul_add, add_comm, add_left_comm, add_assoc,
      mul_assoc, mul_left_comm, mul_comm] using hupper
  have hplain :
      t ≤ t + Real.log (1 + Real.exp (-2 * t)) - Real.log 2 + (β : ℝ) :=
    le_of_mul_le_mul_left hscaled hμ_pos
  nlinarith

/-- If the shifted two-term log-sum-exp is a smooth approximation to absolute value with
positive coefficients `α` and `β`, then `α ≥ 1` and `β ≥ log 2`. -/
theorem absolute_value_log_sum_exp_smoothing_parameter_lower_bounds
    (μ α β : PosReal)
    (happrox :
      IsSmoothApproximation
        (abs : ℝ → ℝ)
        (absolute_value_log_sum_exp_smoothing μ)
        α
        β
        μ) :
    (1 : ℝ) ≤ (α : ℝ) ∧ Real.log 2 ≤ (β : ℝ) := by
  constructor
  · -- The smoothness field makes the derivative `α / μ`-Lipschitz, so the second derivative at
    -- `0` cannot exceed `α / μ`.
    have hderiv_lip :
        LipschitzWith (PosReal.toNNReal α / PosReal.toNNReal μ)
          (deriv (absolute_value_log_sum_exp_smoothing μ)) :=
      ReasLib.Analysis.Calculus.lipschitzWith_deriv_of_is_l_smooth_on_real happrox.smooth
    have hbound :
        ‖deriv (deriv (absolute_value_log_sum_exp_smoothing μ)) 0‖ ≤
          ((PosReal.toNNReal α / PosReal.toNNReal μ : NNReal) : ℝ) := by
      simpa using
        (norm_deriv_le_of_lipschitz hderiv_lip)
    have hsecond :
        ‖deriv (deriv (absolute_value_log_sum_exp_smoothing μ)) 0‖ = (μ : ℝ)⁻¹ := by
      rw [absolute_value_log_sum_exp_smoothing_second_deriv_eq]
      simp [show 0 ≤ (μ : ℝ) by exact le_of_lt (PosReal.coe_pos μ)]
    rw [hsecond, NNReal.coe_div, PosReal.coe_toNNReal, PosReal.coe_toNNReal] at hbound
    have hμ_pos : 0 < (μ : ℝ) := PosReal.coe_pos μ
    have hmul :
        (μ : ℝ) * (μ : ℝ)⁻¹ ≤ (μ : ℝ) * ((α : ℝ) / (μ : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hbound (le_of_lt hμ_pos)
    have hleft : (μ : ℝ) * (μ : ℝ)⁻¹ = 1 := by
      field_simp [(PosReal.coe_pos μ).ne']
    have hright : (μ : ℝ) * ((α : ℝ) / (μ : ℝ)) = (α : ℝ) := by
      field_simp [(PosReal.coe_pos μ).ne']
    rw [hleft, hright] at hmul
    exact hmul
  · -- The exact scaled gap tends to `log 2`, so any valid error parameter must dominate `log 2`.
    let g : ℝ → ℝ := fun t ↦ Real.log 2 - Real.log (1 + Real.exp (-2 * t))
    have hmem :
        ∀ᶠ t : ℝ in Filter.atTop, g t ≤ (β : ℝ) := by
      filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
      exact absolute_value_log_sum_exp_beta_lower_at_scale happrox ht
    have hexp :
        Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) Filter.atTop (nhds 0) := by
      have hneg_two :
          Filter.Tendsto (fun t : ℝ ↦ -2 * t) Filter.atTop Filter.atBot := by
        simpa using Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
      convert Real.tendsto_exp_atBot.comp hneg_two using 1
      rfl
    have hlog :
        Filter.Tendsto (fun t : ℝ ↦ Real.log (1 + Real.exp (-2 * t))) Filter.atTop (nhds 0) := by
      have hcont :
          ContinuousAt (fun s : ℝ ↦ Real.log (1 + s)) 0 := by
        simpa using!
          (Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp
            (continuousAt_const.add continuousAt_id)
      simpa using! hcont.tendsto.comp hexp
    have hlim : Filter.Tendsto g Filter.atTop (nhds (Real.log 2)) := by
      simpa [g] using tendsto_const_nhds.sub hlog
    have hclosed : IsClosed {r : ℝ | r ≤ (β : ℝ)} :=
      isClosed_le continuous_id continuous_const
    have hmem_set :
        ∀ᶠ t : ℝ in Filter.atTop, g t ∈ {r : ℝ | r ≤ (β : ℝ)} := by
      simpa using hmem
    exact hclosed.mem_of_tendsto hlim hmem_set

end ReasLib.Analysis.Convex.AbsoluteValueSmoothing

open ReasLib.Analysis.Convex.AbsoluteValueSmoothing

/-- The scalar square-root smoothing of `|x|`, namely
`norm_smooth_approximation μ : ℝ → ℝ`, is a nonnegative `1 / μ`-smooth approximation
with error parameter `1`. -/
theorem absolute_value_sqrt_smoothing_is_smooth_approximation_nonneg
    (μ : PosReal) :
    IsSmoothApproximationNonneg
      (abs : ℝ → ℝ)
      (norm_smooth_approximation μ)
      1
      1
      μ := by
  have happrox :
      IsSmoothApproximation
        (norm : ℝ → ℝ)
        (norm_smooth_approximation μ)
        1
        1
        μ :=
    norm_smooth_approximation_is_smooth_approximation μ
  simpa [Real.norm_eq_abs] using! happrox.toNonneg

/-- The shifted two-term log-sum-exp smoothing of `|x|` is a nonnegative `1 / μ`-smooth
approximation with error parameter `log 2`, encoded by `log_cardinality_nonneg` at `n = 2`. -/
theorem absolute_value_log_sum_exp_smoothing_is_smooth_approximation_nonneg
    (μ : PosReal) :
    IsSmoothApproximationNonneg
      (abs : ℝ → ℝ)
      (absolute_value_log_sum_exp_smoothing μ)
      1
      (log_cardinality_nonneg (show 0 < 2 by decide))
      μ := by
  -- Restrict the coordinatewise certificate to the line `x ↦ (x, -x)`.
  let pair : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi ![LinearMap.id, -LinearMap.id])
  have hpair (x : ℝ) : pair x = WithLp.toLp 2 ![x, -x] := by
    ext i
    fin_cases i <;> simp [pair, WithLp.coe_symm_linearEquiv]
  have hcoord :=
    coordinatewise_max_shifted_log_sum_exp_is_smooth_approximation_nonneg
      (show 0 < 2 by decide) μ
  have hconvex : ConvexOn ℝ Set.univ (absolute_value_log_sum_exp_smoothing μ) := by
    simpa only [Set.preimage_univ, Function.comp_def, hpair,
      absolute_value_log_sum_exp_smoothing] using! hcoord.convex.comp_linearMap pair
  have hdiff :
      Differentiable ℝ (absolute_value_log_sum_exp_smoothing μ) := by
    intro x
    exact (absolute_value_log_sum_exp_smoothing_hasDerivAt μ x).differentiableAt
  have hderiv_diff :
      Differentiable ℝ (deriv (absolute_value_log_sum_exp_smoothing μ)) := by
    intro x
    exact (absolute_value_log_sum_exp_smoothing_deriv_hasDerivAt μ x).differentiableAt
  have hderiv_lip :
      LipschitzWith (1 / PosReal.toNNReal μ) (deriv (absolute_value_log_sum_exp_smoothing μ)) := by
    -- The second derivative is nonnegative and bounded above by `1 / μ`.
    refine lipschitzWith_of_nnnorm_deriv_le hderiv_diff ?_
    intro x
    have hμinv_nonneg : 0 ≤ (μ : ℝ)⁻¹ := by
      exact inv_nonneg.mpr (le_of_lt (PosReal.coe_pos μ))
    have hcosh_sq_ge_one : 1 ≤ Real.cosh (x / (μ : ℝ)) ^ (2 : ℕ) := by
      nlinarith [Real.one_le_cosh (x / (μ : ℝ))]
    have hsecond_nonneg :
        0 ≤ (μ : ℝ)⁻¹ / Real.cosh (x / (μ : ℝ)) ^ (2 : ℕ) := by
      have hcosh_sq_nonneg : 0 ≤ Real.cosh (x / (μ : ℝ)) ^ (2 : ℕ) := by positivity
      exact div_nonneg hμinv_nonneg hcosh_sq_nonneg
    have hbound :
        (μ : ℝ)⁻¹ / Real.cosh (x / (μ : ℝ)) ^ (2 : ℕ) ≤ (μ : ℝ)⁻¹ := by
      exact div_le_self hμinv_nonneg hcosh_sq_ge_one
    have hbound_real :
        (((‖deriv (deriv (absolute_value_log_sum_exp_smoothing μ)) x‖₊ : NNReal) : ℝ)) ≤
          ((((1 : NNReal) / PosReal.toNNReal μ : NNReal) : ℝ)) := by
      rw [absolute_value_log_sum_exp_smoothing_second_deriv_eq, Real.nnnorm_of_nonneg hsecond_nonneg]
      calc
        (μ : ℝ)⁻¹ / Real.cosh (x / (μ : ℝ)) ^ (2 : ℕ) ≤ (μ : ℝ)⁻¹ := hbound
        _ = ((((1 : NNReal) / PosReal.toNNReal μ : NNReal) : ℝ)) := by
              simp [PosReal.coe_toNNReal, div_eq_mul_inv]
    exact_mod_cast hbound_real
  have hsmooth :
      is_l_smooth_on
        (absolute_value_log_sum_exp_smoothing μ)
        Set.univ
        (1 / PosReal.toNNReal μ) :=
    ReasLib.Analysis.Calculus.is_l_smooth_on_of_lipschitzWith_deriv_real hdiff hderiv_lip
  have hmax (x : ℝ) : coordinatewiseMax (![x, -x] : Fin 2 → ℝ) = abs x :=
    coordinatewiseMax_pair_eq_abs x
  refine ⟨hconvex, ?_, ?_, hsmooth⟩
  · intro x
    simpa only [hmax, absolute_value_log_sum_exp_smoothing] using!
      hcoord.lower_le (WithLp.toLp 2 ![x, -x])
  · intro x
    simpa only [hmax, absolute_value_log_sum_exp_smoothing] using!
      hcoord.upper_le (WithLp.toLp 2 ![x, -x])

/-- The Huber smoothing of `|x|` is a nonnegative `1 / μ`-smooth approximation with error
parameter `1 / 2`. -/
theorem absolute_value_huber_smoothing_is_smooth_approximation_nonneg
    (μ : PosReal) :
    IsSmoothApproximationNonneg
      (abs : ℝ → ℝ)
      (huber_function μ : ℝ → ℝ)
      1
      ((1 : NNReal) / 2)
      μ := by
  have hhalf :
      PosReal.toNNReal ((1 : PosReal) / (1 + 1)) = (1 : NNReal) / 2 := by
    ext
    norm_num [PosReal.coe_one, PosReal.coe_add, PosReal.coe_div]
  have happrox :
      IsSmoothApproximation
        (norm : ℝ → ℝ)
        (huber_function μ : ℝ → ℝ)
        1
        ((1 : PosReal) / (1 + 1))
        μ :=
    norm_huber_is_smooth_approximation μ
  simpa [Real.norm_eq_abs, hhalf] using! happrox.toNonneg

/-- Any nonnegative smooth-approximation parameter for the square-root smoothing of `|x|` is at
least `1`, and the certificate with error coefficient `1` attains the bound. The one-sided
gap tends to `μ` as `|x|` tends to infinity. -/
theorem absolute_value_sqrt_smoothing_parameter_lower_bound
    {μ : PosReal} {β : NNReal}
    (happrox :
      IsSmoothApproximationNonneg
        (abs : ℝ → ℝ)
        (norm_smooth_approximation μ)
        1
        β
        μ) :
    (1 : NNReal) ≤ β := by
  -- Evaluate the square-root gap at the positive point `x = μ / (1 - β)`.
  by_contra hβ
  have hμ_pos : 0 < (μ : ℝ) := PosReal.coe_pos μ
  have hβ_nonneg : 0 ≤ (β : ℝ) := β.2
  have hβ_not_real : ¬ (1 : ℝ) ≤ (β : ℝ) := by
    intro hβ_real
    apply hβ
    exact_mod_cast hβ_real
  have hβlt : (β : ℝ) < 1 := by
    linarith
  let x : ℝ := (μ : ℝ) / (1 - (β : ℝ))
  have hden_pos : 0 < 1 - (β : ℝ) := by
    linarith
  have hx_pos : 0 < x := by
    dsimp [x]
    exact div_pos hμ_pos hden_pos
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hupper := happrox.upper_le x
  rw [norm_smooth_approximation_apply, Real.norm_eq_abs, abs_of_pos hx_pos] at hupper
  -- Rearranging `upper_le` makes the contradiction target a lower bound on the square root.
  have hsqrt_ge : x + (μ : ℝ) - (β : ℝ) * (μ : ℝ) ≤ Real.sqrt (x ^ 2 + (μ : ℝ) ^ 2) := by
    linarith
  -- The chosen witness forces the right-hand side to be strictly smaller than that lower bound.
  have hsqrt_arg_nonneg : 0 ≤ x ^ 2 + (μ : ℝ) ^ 2 := by
    positivity
  have hrhs_pos : 0 < x + (μ : ℝ) ^ 2 / x := by
    positivity
  have hsq :
      x ^ 2 + (μ : ℝ) ^ 2 < (x + (μ : ℝ) ^ 2 / x) ^ 2 := by
    field_simp [hx_ne]
    nlinarith [sq_pos_of_pos hμ_pos]
  have hsqrt_lt : Real.sqrt (x ^ 2 + (μ : ℝ) ^ 2) < x + (μ : ℝ) ^ 2 / x := by
    exact (Real.sqrt_lt hsqrt_arg_nonneg hrhs_pos.le).2 hsq
  have hrewrite : x + (μ : ℝ) - (β : ℝ) * (μ : ℝ) = x + (μ : ℝ) ^ 2 / x := by
    dsimp [x]
    field_simp [hden_pos.ne']
    ring
  rw [hrewrite] at hsqrt_ge
  linarith

/-- Any admissible nonnegative error parameter for the shifted
log-sum-exp smoothing of `|x|` is strictly positive. -/
lemma absolute_value_log_sum_exp_smoothing_parameter_pos
    {μ : PosReal} {β : NNReal}
    (happrox :
      IsSmoothApproximationNonneg
        (abs : ℝ → ℝ)
        (absolute_value_log_sum_exp_smoothing μ)
        1
        β
        μ) :
    0 < (β : ℝ) := by
  -- Evaluate the approximation inequality at `x = μ`, where the smoothing is strictly below `μ`.
  have hμ_pos : 0 < (μ : ℝ) := PosReal.coe_pos μ
  have hμ_ne : (μ : ℝ) ≠ 0 := hμ_pos.ne'
  have hβ_nonneg : 0 ≤ (β : ℝ) := β.2
  have hdiv : ((μ : ℝ) / (μ : ℝ)) = 1 := by
    field_simp [hμ_ne]
  have hnegdiv : (-(μ : ℝ) / (μ : ℝ)) = -1 := by
    field_simp [hμ_ne]
  have hupper := happrox.upper_le (μ : ℝ)
  rw [abs_of_pos hμ_pos, absolute_value_log_sum_exp_smoothing_apply, hdiv, hnegdiv] at hupper
  -- Compare the logarithm input with `2 * exp 1`, which gives the strict gap at `x = μ`.
  have hexp_lt : Real.exp (-1 : ℝ) < Real.exp (1 : ℝ) := by
    gcongr
    norm_num
  have hsum_lt :
      Real.exp (1 : ℝ) + Real.exp (-1 : ℝ) < Real.exp (1 : ℝ) + Real.exp (1 : ℝ) := by
    linarith
  have hsum_pos : 0 < Real.exp (1 : ℝ) + Real.exp (-1 : ℝ) := by
    positivity
  have hlog_lt :
      Real.log (Real.exp (1 : ℝ) + Real.exp (-1 : ℝ)) <
        Real.log (Real.exp (1 : ℝ) + Real.exp (1 : ℝ)) := by
    exact Real.log_lt_log hsum_pos hsum_lt
  have htwo_ne : (2 : ℝ) ≠ 0 := by
    norm_num
  have hexp_one_ne : Real.exp (1 : ℝ) ≠ 0 := by
    exact (Real.exp_pos 1).ne'
  have hsum_eq : Real.exp (1 : ℝ) + Real.exp (1 : ℝ) = 2 * Real.exp (1 : ℝ) := by
    ring
  have hlog_two :
      Real.log (Real.exp (1 : ℝ) + Real.exp (1 : ℝ)) = Real.log 2 + 1 := by
    rw [hsum_eq, Real.log_mul htwo_ne hexp_one_ne, Real.log_exp]
  have hvalue_lt :
      (μ : ℝ) * Real.log (Real.exp (1 : ℝ) + Real.exp (-1 : ℝ)) - (μ : ℝ) * Real.log 2 <
        (μ : ℝ) := by
    rw [hlog_two] at hlog_lt
    nlinarith
  have hβμ_pos : 0 < (β : ℝ) * (μ : ℝ) := by
    linarith
  nlinarith

/-- Any nonnegative smooth-approximation parameter for the shifted log-sum-exp smoothing of `|x|`
is at least `1 / 2`. -/
theorem absolute_value_log_sum_exp_smoothing_parameter_lower_bound_half
    {μ : PosReal} {β : NNReal}
    (happrox :
      IsSmoothApproximationNonneg
        (abs : ℝ → ℝ)
        (absolute_value_log_sum_exp_smoothing μ)
        1
        β
        μ) :
    ((1 : NNReal) / 2) ≤ β := by
  -- Repackage the nonnegative coefficient to apply the sharp positive-parameter bound.
  have hβ_pos : 0 < (β : ℝ) :=
    absolute_value_log_sum_exp_smoothing_parameter_pos happrox
  let βpos : PosReal := ⟨(β : ℝ), hβ_pos⟩
  have happroxPos :
      IsSmoothApproximation
        (abs : ℝ → ℝ)
        (absolute_value_log_sum_exp_smoothing μ)
        1
        βpos
        μ := by
    simpa [βpos] using! happrox
  have hlog_le : Real.log 2 ≤ (β : ℝ) := by
    exact (absolute_value_log_sum_exp_smoothing_parameter_lower_bounds μ 1 βpos happroxPos).2
  -- The standard estimate `1 / 2 ≤ log 2` finishes the comparison.
  have htwo_pos : 0 < (2 : ℝ) := by
    norm_num
  have hhalf_le_log : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hlog_aux := Real.one_sub_inv_le_log_of_pos htwo_pos
    norm_num at hlog_aux
    exact hlog_aux
  have hhalf_le_beta : (1 : ℝ) / 2 ≤ (β : ℝ) := le_trans hhalf_le_log hlog_le
  exact_mod_cast hhalf_le_beta

/-- Any nonnegative smooth-approximation parameter for the Huber smoothing of `|x|` is at least
`1 / 2`. On the affine branch `|x| > μ`, the gap is exactly `μ / 2`. -/
theorem absolute_value_huber_smoothing_parameter_lower_bound
    {μ : PosReal} {β : NNReal}
    (happrox :
      IsSmoothApproximationNonneg
        (abs : ℝ → ℝ)
        (huber_function μ : ℝ → ℝ)
        1
        β
        μ) :
    ((1 : NNReal) / 2) ≤ β := by
  -- Evaluate the approximation inequality at a point on the affine Huber branch.
  have hx_pos : 0 < ((μ : ℝ) + 1 : ℝ) := by
    exact add_pos (PosReal.coe_pos μ) zero_lt_one
  have hx_abs : |((μ : ℝ) + 1 : ℝ)| = (μ : ℝ) + 1 := abs_of_pos hx_pos
  have hlt : (μ : ℝ) < ((μ : ℝ) + 1 : ℝ) := by
    linarith
  have houter : (μ : ℝ) < ‖((μ : ℝ) + 1 : ℝ)‖ := by
    simp [Real.norm_eq_abs, hx_abs, hlt]
  have hupper := happrox.upper_le (((μ : ℝ) + 1 : ℝ))
  rw [hx_abs, huber_function_of_mu_lt_norm μ houter, Real.norm_eq_abs, hx_abs] at hupper
  have hβ_real : (1 : ℝ) / 2 ≤ (β : ℝ) := by
    nlinarith [PosReal.coe_pos μ, hupper]
  exact_mod_cast hβ_real

/-- Among the three constructed `1 / μ`-smooth approximations of `|x|`, the Huber
function has the smallest uniform approximation-error parameter. -/
theorem absolute_value_huber_smoothing_has_tightest_uniform_error_bound
    (μ : PosReal) :
    IsLeast
      {β : NNReal |
        IsSmoothApproximationNonneg
            (abs : ℝ → ℝ)
            (norm_smooth_approximation μ)
            1 β μ ∨
          IsSmoothApproximationNonneg
            (abs : ℝ → ℝ)
            (absolute_value_log_sum_exp_smoothing μ)
            1 β μ ∨
          IsSmoothApproximationNonneg
            (abs : ℝ → ℝ)
            (huber_function μ : ℝ → ℝ)
            1 β μ}
      ((1 : NNReal) / 2) := by
  refine ⟨?_, ?_⟩
  · exact Or.inr <| Or.inr <| absolute_value_huber_smoothing_is_smooth_approximation_nonneg μ
  · intro β hβ
    rcases hβ with hsqrt | hlog | hhuber
    · exact le_trans (by norm_num : ((1 : NNReal) / 2) ≤ 1)
        (absolute_value_sqrt_smoothing_parameter_lower_bound hsqrt)
    · exact absolute_value_log_sum_exp_smoothing_parameter_lower_bound_half hlog
    · exact absolute_value_huber_smoothing_parameter_lower_bound hhuber
