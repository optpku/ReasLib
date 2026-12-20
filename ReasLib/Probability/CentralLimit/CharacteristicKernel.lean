/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import all ReasLib.Analysis.Complex.ExpTaylor

/-!
# Characteristic-function kernels for central limit theorems

The module develops two bounded continuous kernels at each real frequency
`t`. The weighted characteristic-function remainder uses a correction
adapted to the weight `x² / (1 + x²)`. The centered quadratic kernel
subtracts the constant and linear terms of the complex exponential and
divides by `x²` away from zero. Both extend continuously to the value
`-t² / 2` at zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open Filter Set
open scoped BigOperators BoundedContinuousFunction Topology

namespace ProbabilityTheory

noncomputable section

/-- The weighted characteristic-function remainder `f_t` used in the central limit theorem.
At the origin it is defined by its continuous extension value `-t^2 / 2`. -/
@[expose] def weightedCharFunRemainder (t : ℝ) : ℝ → ℂ :=
  fun x ↦
    if x = 0 then
      (-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ)
    else
      (((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) : ℂ) *
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
          Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ))

/-- The weighted characteristic-function remainder at frequency `t` takes the value
`-t^2 / 2` at the origin. -/
theorem weightedCharFunRemainder_apply_zero (t : ℝ) :
    weightedCharFunRemainder t 0 = (-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ) := by
  -- The zero branch of the defining `if` is the prescribed continuous extension value.
  simp [weightedCharFunRemainder]

/-- Away from `0`, the weighted characteristic-function remainder is
`((1 + x^2) / x^2) * (exp (itx) - 1 - i t x / (1 + x^2))`. -/
theorem weightedCharFunRemainder_apply_ne_zero (t x : ℝ) (hx : x ≠ 0) :
    weightedCharFunRemainder t x =
      (((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) : ℂ) *
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
          Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ)) := by
  -- Away from the origin, the defining `if` immediately collapses to the textbook formula.
  simp [weightedCharFunRemainder, hx]

/-- After weighting by `(1 + x^2) / x^2`, the difference of the linear Taylor term and
the rational linear correction is `I * (t * x)` for `x ≠ 0`. -/
private lemma weightedCharFunRemainder_linearCorrection (t x : ℝ) (hx : x ≠ 0) :
    ((((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) : ℂ) *
        ((((t * x : ℝ) : ℂ) * Complex.I) - Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ))) =
      Complex.I * (t * x : ℝ) := by
  have hx2 : (x ^ (2 : ℕ) : ℝ) ≠ 0 := pow_ne_zero 2 hx
  have h1x2 : (1 + x ^ (2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hreal :
      ((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ)) * ((t * x) - t * x / (1 + x ^ (2 : ℕ))) = t * x := by
    -- Clearing the `x^2` denominator leaves a scalar identity in `ℝ`.
    field_simp [hx2, h1x2]
    ring
  -- Pull out the common factor `I`, then finish with the real identity above.
  calc
    ((((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) : ℂ) *
        ((((t * x : ℝ) : ℂ) * Complex.I) - Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ))) =
        Complex.I *
          ((((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ)) * ((t * x) - t * x / (1 + x ^ (2 : ℕ))) : ℝ) : ℂ) := by
            simp [sub_eq_add_neg]
            ring
    _ = Complex.I * (t * x : ℝ) := by rw [hreal]

/-- For `x ≠ 0`, the weighted quadratic Taylor term plus `t^2 / 2` is
`-(t^2 * x^2) / 2`. -/
private lemma weightedCharFunRemainder_quadraticCorrection (t x : ℝ) (hx : x ≠ 0) :
    ((((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) : ℂ) *
        ((((t * x : ℝ) : ℂ) * Complex.I) ^ (2 : ℕ) / 2)) + ((t ^ (2 : ℕ) / 2 : ℝ) : ℂ) =
      -((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ) := by
  have hx2 : (x ^ (2 : ℕ) : ℝ) ≠ 0 := pow_ne_zero 2 hx
  have hreal :
      ((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ)) * (-(t * x) ^ (2 : ℕ) / 2) + t ^ (2 : ℕ) / 2 =
        -(t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2) := by
    -- Clearing the `x^2` denominator again reduces the goal to a real polynomial identity.
    field_simp [hx2]
    ring
  have hzsq : ((((t * x : ℝ) : ℂ) * Complex.I) ^ (2 : ℕ)) = -(((t * x) ^ (2 : ℕ) : ℝ) : ℂ) := by
    -- The quadratic term of `exp (itx)` is `-(t*x)^2`.
    apply Complex.ext <;> simp [pow_two, mul_left_comm, mul_comm]
  -- Normalize `I^2 = -1`, then rewrite the remaining real scalar identity.
  calc
    ((((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) : ℂ) *
        ((((t * x : ℝ) : ℂ) * Complex.I) ^ (2 : ℕ) / 2)) + ((t ^ (2 : ℕ) / 2 : ℝ) : ℂ) =
        ((((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ)) * (-(t * x) ^ (2 : ℕ) / 2) + t ^ (2 : ℕ) / 2 : ℝ) : ℂ) := by
          rw [hzsq]
          simp
    _ = -((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ) := by
          simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) hreal

/-- For `|u| ≤ 1`, the exponential of `u I` differs from its quadratic Taylor polynomial
in norm by at most `(2 / 9) * |u|^3`. -/
private lemma norm_expMulI_sub_taylorTwo_le (u : ℝ) (hu : |u| ≤ 1) :
    ‖Complex.exp (((u : ℝ) : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 3, ((((u : ℝ) : ℂ) * Complex.I) ^ m / m.factorial)‖ ≤
      (2 / 9 : ℝ) * |u| ^ 3 := by
  have huComplex : ‖(((u : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hu
  have hnorm : ‖(((u : ℝ) : ℂ) * Complex.I)‖ = |u| := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  -- Apply the general complex exponential Taylor bound with `n = 3`.
  calc
    ‖Complex.exp (((u : ℝ) : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 3, ((((u : ℝ) : ℂ) * Complex.I) ^ m / m.factorial)‖ ≤
        ‖(((u : ℝ) : ℂ) * Complex.I)‖ ^ 3 * ((4 : ℝ) * ((Nat.factorial 3 : ℕ) * 3 : ℝ)⁻¹) := by
          simpa using (Complex.exp_bound (x := (((u : ℝ) : ℂ) * Complex.I)) huComplex
            (n := 3) (by decide : 0 < 3))
    _ = (2 / 9 : ℝ) * |u| ^ 3 := by
          rw [hnorm]
          norm_num
          ring

/-- Multiplying a real scalar by the complex imaginary unit gives a complex number
whose norm is the absolute value of that scalar. -/
private lemma norm_I_mul_ofReal (r : ℝ) : ‖Complex.I * (r : ℂ)‖ = |r| := by
  -- This is the only recurring norm/coercion bridge needed in the remaining estimates.
  simp [Complex.norm_real, Real.norm_eq_abs]

/-- For `x ≠ 0`, the weighted characteristic-function remainder minus its value at
the origin is the weighted cubic exponential remainder plus the linear and quadratic
corrections. -/
private lemma weightedCharFunRemainder_sub_apply_zero_eq (t x : ℝ) (hx : x ≠ 0) :
    weightedCharFunRemainder t x - weightedCharFunRemainder t 0 =
      ((((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) : ℂ) *
          (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
            ∑ m ∈ Finset.range 3, ((((t * x : ℝ) : ℂ) * Complex.I) ^ m / m.factorial))) +
        (Complex.I * (t * x : ℝ) - ((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ)) := by
  let a : ℂ := (((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) : ℂ)
  let z : ℂ := (((t * x : ℝ) : ℂ) * Complex.I)
  have hsum : ∑ m ∈ Finset.range 3, z ^ m / m.factorial = 1 + z + z ^ (2 : ℕ) / 2 := by
    norm_num [Finset.sum_range_succ, z, pow_two]
  have hlin : a * (z - Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ)) = Complex.I * (t * x : ℝ) := by
    simpa [a, z] using weightedCharFunRemainder_linearCorrection t x hx
  have hquad :
      a * (z ^ (2 : ℕ) / 2) + ((t ^ (2 : ℕ) / 2 : ℝ) : ℂ) =
        -((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ) := by
    simpa [a, z] using weightedCharFunRemainder_quadraticCorrection t x hx
  -- Expand the third-order Taylor polynomial and fold the linear and quadratic corrections into
  -- their dedicated helper lemmas.
  calc
    weightedCharFunRemainder t x - weightedCharFunRemainder t 0 =
        a * (Complex.exp z - 1 - Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ)) +
          ((t ^ (2 : ℕ) / 2 : ℝ) : ℂ) := by
            rw [weightedCharFunRemainder_apply_ne_zero t x hx, weightedCharFunRemainder_apply_zero]
            simp [a, z]
    _ = a * (Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / m.factorial) +
          (a * (z - Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ)) +
            (a * (z ^ (2 : ℕ) / 2) + ((t ^ (2 : ℕ) / 2 : ℝ) : ℂ))) := by
              rw [hsum]
              ring
    _ = a * (Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / m.factorial) +
          (Complex.I * (t * x : ℝ) - ((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ)) := by
            rw [hlin, hquad]
            ring
    _ = ((((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) : ℂ) *
          (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
            ∑ m ∈ Finset.range 3, ((((t * x : ℝ) : ℂ) * Complex.I) ^ m / m.factorial))) +
        (Complex.I * (t * x : ℝ) - ((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ)) := by
          simp [a, z]

/-- Near the origin, the weighted characteristic-function remainder at frequency `t`
differs from its value at zero by at most `(|t|^3 + |t| + t^2 / 2) * |x|`. -/
private lemma norm_weightedCharFunRemainder_sub_apply_zero_eventually_le (t : ℝ) :
    ∀ᶠ x in nhds 0,
      ‖weightedCharFunRemainder t x - weightedCharFunRemainder t 0‖ ≤
        (|t| ^ 3 + |t| + t ^ (2 : ℕ) / 2) * |x| := by
  have hx_small : ∀ᶠ x : ℝ in 𝓝 0, |x| ≤ 1 := by
    -- Work in a neighborhood where `x` stays inside the unit ball.
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
    exact le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
  have htx_small : ∀ᶠ x : ℝ in 𝓝 0, |t * x| ≤ 1 := by
    -- The Taylor remainder estimate also needs `|t * x| ≤ 1`.
    have hmul : Tendsto (fun x : ℝ ↦ t * x) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ ↦ t * x) := continuous_const.mul continuous_id
      simpa using hcont.tendsto (0 : ℝ)
    filter_upwards [hmul (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx
    exact le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
  filter_upwards [hx_small, htx_small] with x hxabs htxabs
  by_cases hx0 : x = 0
  · -- At the origin the desired estimate is immediate.
    simp [hx0]
  · -- Away from `0`, rewrite with the repaired Taylor decomposition and bound each summand.
    have hxsq_le_one_abs : |x| ^ (2 : ℕ) ≤ 1 := by
      nlinarith [abs_nonneg x, hxabs]
    have hxsq_le_one : x ^ (2 : ℕ) ≤ 1 := by
      simpa [sq_abs] using hxsq_le_one_abs
    have hxsq_le_abs : x ^ (2 : ℕ) ≤ |x| := by
      have : |x| ^ (2 : ℕ) ≤ |x| := by
        nlinarith [abs_nonneg x, hxabs]
      simpa [sq_abs] using this
    let A : ℝ := (1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ)
    let R : ℂ :=
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 3, ((((t * x : ℝ) : ℂ) * Complex.I) ^ m / m.factorial)
    have hA_nonneg : 0 ≤ A := by
      have hx2pos : 0 < x ^ (2 : ℕ) := by
        simpa [pow_two] using sq_pos_of_ne_zero hx0
      dsimp [A]
      exact div_nonneg (by positivity) hx2pos.le
    have hR_bound : ‖R‖ ≤ (2 / 9 : ℝ) * |t * x| ^ 3 := by
      simpa [R] using norm_expMulI_sub_taylorTwo_le (t * x) htxabs
    have hR_term :
        ‖(A : ℂ) * R‖ ≤ |t| ^ 3 * |x| := by
      have habs0 : |x| ≠ 0 := abs_ne_zero.mpr hx0
      have hfactor :
          A * ((2 / 9 : ℝ) * |t * x| ^ 3) =
            (2 / 9 : ℝ) * (1 + x ^ (2 : ℕ)) * |t| ^ 3 * |x| := by
        dsimp [A]
        rw [abs_mul, mul_pow]
        rw [show (x ^ (2 : ℕ) : ℝ) = |x| ^ (2 : ℕ) by rw [sq_abs]]
        field_simp [habs0]
      have hsmallFactor : (2 / 9 : ℝ) * (1 + x ^ (2 : ℕ)) ≤ 1 := by
        nlinarith
      have hnonneg_tx : 0 ≤ |t| ^ 3 * |x| := by
        positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA_nonneg]
      calc
        A * ‖R‖ ≤ A * ((2 / 9 : ℝ) * |t * x| ^ 3) := by
          gcongr
        _ = (2 / 9 : ℝ) * (1 + x ^ (2 : ℕ)) * |t| ^ 3 * |x| := hfactor
        _ ≤ 1 * (|t| ^ 3 * |x|) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_right hsmallFactor hnonneg_tx
        _ = |t| ^ 3 * |x| := by ring
    have hcorrection :
        ‖Complex.I * (t * x : ℝ) - ((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ)‖ ≤
          |t| * |x| + (t ^ (2 : ℕ) / 2) * |x| := by
      -- The linear and quadratic correction terms are each `O(|x|)` on `|x| ≤ 1`.
      calc
        ‖Complex.I * (t * x : ℝ) - ((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ)‖
            ≤ ‖Complex.I * (t * x : ℝ)‖ +
                ‖((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ)‖ := by
                  exact norm_sub_le _ _
        _ = |t * x| + |t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2| := by
              rw [norm_I_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
        _ = |t| * |x| + t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 := by
              have hquad_nonneg : 0 ≤ t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 := by
                positivity
              rw [abs_mul, abs_of_nonneg hquad_nonneg]
        _ ≤ |t| * |x| + (t ^ (2 : ℕ) / 2) * |x| := by
              nlinarith
    have hsplit := weightedCharFunRemainder_sub_apply_zero_eq t x hx0
    have hsplit' :
        weightedCharFunRemainder t x - weightedCharFunRemainder t 0 =
          (A : ℂ) * R +
            (Complex.I * (t * x : ℝ) - ((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ)) := by
      simpa [A, R] using hsplit
    calc
      ‖weightedCharFunRemainder t x - weightedCharFunRemainder t 0‖
          = ‖(A : ℂ) * R +
              (Complex.I * (t * x : ℝ) - ((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ))‖ := by
                rw [hsplit']
      _ ≤ ‖(A : ℂ) * R‖ +
              ‖Complex.I * (t * x : ℝ) - ((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ)‖ := by
                exact norm_add_le _ _
      _ ≤ |t| ^ 3 * |x| + (|t| * |x| + (t ^ (2 : ℕ) / 2) * |x|) := by
            gcongr
      _ = (|t| ^ 3 + |t| + t ^ (2 : ℕ) / 2) * |x| := by
            ring

/-- On `1 ≤ |x|`, the weighted characteristic-function remainder at frequency `t`
has norm at most `4 + 2 * |t|`. -/
private lemma norm_weightedCharFunRemainder_le_of_one_le_abs (t x : ℝ) (hx : 1 ≤ |x|) :
    ‖weightedCharFunRemainder t x‖ ≤ 4 + 2 * |t| := by
  have hx0 : x ≠ 0 := by
    exact abs_ne_zero.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
  have hxsq_ge_one_abs : 1 ≤ |x| ^ (2 : ℕ) := by
    nlinarith [abs_nonneg x, hx]
  have hxsq_ge_one : 1 ≤ x ^ (2 : ℕ) := by
    simpa [sq_abs] using hxsq_ge_one_abs
  have hprefactor_nonneg : 0 ≤ ((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) := by
    have hx2pos : 0 < x ^ (2 : ℕ) := by
      simpa [pow_two] using sq_pos_of_ne_zero hx0
    exact div_nonneg (by positivity) hx2pos.le
  have hprefactor_le_two : ((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) ≤ 2 := by
    have hx2pos : 0 < x ^ (2 : ℕ) := by
      simpa [pow_two] using sq_pos_of_ne_zero hx0
    refine (div_le_iff₀ hx2pos).2 ?_
    nlinarith
  have hratio_le_one : |x| / (1 + x ^ (2 : ℕ)) ≤ 1 := by
    have hden : 0 < 1 + x ^ (2 : ℕ) := by positivity
    have hx_le_den : |x| ≤ 1 + x ^ (2 : ℕ) := by
      have hxsq_ge_abs : |x| ≤ x ^ (2 : ℕ) := by
        nlinarith [abs_nonneg x, hx, sq_abs x]
      nlinarith
    exact (div_le_iff₀ hden).2 (by simpa using hx_le_den)
  have hcorrection_le : |t * x / (1 + x ^ (2 : ℕ))| ≤ |t| := by
    have hden : 0 < 1 + x ^ (2 : ℕ) := by positivity
    calc
      |t * x / (1 + x ^ (2 : ℕ))|
          = |t| * (|x| / (1 + x ^ (2 : ℕ))) := by
              rw [abs_div, abs_mul, abs_of_pos hden]
              ring
      _ ≤ |t| * 1 := by
            gcongr
      _ = |t| := by ring
  -- Bound the explicit off-zero branch term-by-term, then use the textbook prefactor estimate.
  rw [weightedCharFunRemainder_apply_ne_zero t x hx0]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hprefactor_nonneg]
  calc
    ((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) *
        ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
            Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ)‖
        ≤ ((1 + x ^ (2 : ℕ)) / x ^ (2 : ℕ) : ℝ) * (2 + |t|) := by
            gcongr
            calc
              ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
                  Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ)‖
                  ≤ ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1‖ +
                      ‖Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ)‖ := by
                        exact norm_sub_le _ _
              _ ≤ (‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) +
                    ‖Complex.I * (t * x / (1 + x ^ (2 : ℕ)) : ℝ)‖ := by
                      gcongr
                      exact norm_sub_le _ _
              _ = 2 + |t * x / (1 + x ^ (2 : ℕ))| := by
                    rw [Complex.norm_exp_ofReal_mul_I (t * x), norm_I_mul_ofReal]
                    norm_num
              _ ≤ 2 + |t| := by
                    gcongr
    _ ≤ 2 * (2 + |t|) := by
          gcongr
    _ = 4 + 2 * |t| := by
          ring

/-- For every real frequency `t`, the weighted characteristic-function remainder `f_t` is
continuous on `ℝ`. -/
theorem continuous_weightedCharFunRemainder (t : ℝ) :
    Continuous (weightedCharFunRemainder t) := by
  refine continuous_iff_continuousAt.2 ?_
  intro x
  by_cases hx : x = 0
  · subst hx
    -- Route correction: use the eventual linear bound to squeeze the difference to `0`.
    show Tendsto (weightedCharFunRemainder t) (𝓝 0) (𝓝 (weightedCharFunRemainder t 0))
    have hbound := norm_weightedCharFunRemainder_sub_apply_zero_eventually_le t
    have hlim :
        Tendsto (fun y : ℝ ↦ (|t| ^ 3 + |t| + t ^ (2 : ℕ) / 2) * |y|) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun y : ℝ ↦ (|t| ^ 3 + |t| + t ^ (2 : ℕ) / 2) * |y|) :=
        continuous_const.mul continuous_abs
      simpa using hcont.tendsto (0 : ℝ)
    have hzero :
        Tendsto (fun y : ℝ ↦ weightedCharFunRemainder t y - weightedCharFunRemainder t 0) (𝓝 0) (𝓝 0) :=
      squeeze_zero_norm' hbound hlim
    have hsum :
        Tendsto
          (fun y : ℝ ↦
            (weightedCharFunRemainder t y - weightedCharFunRemainder t 0) + weightedCharFunRemainder t 0)
          (𝓝 0) (𝓝 (0 + weightedCharFunRemainder t 0)) :=
      hzero.add tendsto_const_nhds
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsum
  · -- Away from `0`, the function agrees locally with its explicit rational-exponential branch.
    let g : ℝ → ℂ := fun y ↦
      (((1 + y ^ (2 : ℕ)) / y ^ (2 : ℕ) : ℝ) : ℂ) *
        (Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) - 1 -
          Complex.I * (t * y / (1 + y ^ (2 : ℕ)) : ℝ))
    have hEq : weightedCharFunRemainder t =ᶠ[𝓝 x] g := by
      have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := by
        exact IsOpen.mem_nhds isOpen_ne hx
      filter_upwards [hne] with y hy
      simp [weightedCharFunRemainder, g, hy]
    refine (continuousAt_congr hEq).2 ?_
    have hx2 : x ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hx
    have hone_add_sq : (1 + x ^ (2 : ℕ) : ℝ) ≠ 0 := by positivity
    -- The explicit branch is a product of continuous operations at any nonzero point.
    dsimp [g]
    have hpow : ContinuousAt (fun y : ℝ ↦ y ^ (2 : ℕ)) x := by
      fun_prop
    have hpref : ContinuousAt (fun y : ℝ ↦ (((1 + y ^ (2 : ℕ)) / y ^ (2 : ℕ) : ℝ) : ℂ)) x := by
      exact Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.add hpow).div hpow hx2)
    have htx : ContinuousAt (fun y : ℝ ↦ t * y) x := by
      fun_prop
    have hexp :
        ContinuousAt (fun y : ℝ ↦ Complex.exp (((t * y : ℝ) : ℂ) * Complex.I)) x := by
      exact Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp htx).mul continuousAt_const)
    have hcorrReal : ContinuousAt (fun y : ℝ ↦ t * y / (1 + y ^ (2 : ℕ))) x := by
      exact htx.div (continuousAt_const.add hpow) hone_add_sq
    have hcorr : ContinuousAt
        (fun y : ℝ ↦ Complex.I * (t * y / (1 + y ^ (2 : ℕ)) : ℝ)) x := by
      exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hcorrReal)
    exact hpref.mul ((hexp.sub continuousAt_const).sub hcorr)

/-- For every real frequency `t`, the range of the weighted characteristic-function
remainder `f_t` is bounded in `ℂ`. -/
theorem isBounded_range_weightedCharFunRemainder (t : ℝ) :
    Bornology.IsBounded (Set.range (weightedCharFunRemainder t)) := by
  -- Bound the compact core `[-1,1]` by continuity, then use the exterior estimate outside it.
  obtain ⟨Ccore, hcore⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (f := weightedCharFunRemainder t)
      (continuous_weightedCharFunRemainder t).continuousOn
  refine (isBounded_iff_forall_norm_le).2 ?_
  refine ⟨max Ccore (4 + 2 * |t|), ?_⟩
  intro z hz
  rcases hz with ⟨x, rfl⟩
  by_cases hx : |x| ≤ 1
  · -- On the compact core, reuse the bound extracted from continuity.
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      simpa [abs_le] using hx
    exact (hcore x hx_mem).trans (le_max_left _ _)
  · -- Outside the core, the explicit textbook estimate is uniform.
    have hx' : 1 ≤ |x| := by
      linarith
    exact (norm_weightedCharFunRemainder_le_of_one_le_abs t x hx').trans (le_max_right _ _)

/-- For every real frequency `t`, the weighted characteristic-function remainder `f_t`
viewed as an element of `C_b(ℝ, ℂ)`. -/
@[expose] def weightedCharFunRemainderBCF (t : ℝ) : ℝ →ᵇ ℂ :=
  { toContinuousMap := ⟨weightedCharFunRemainder t, continuous_weightedCharFunRemainder t⟩
    map_bounded' := Metric.isBounded_range_iff.1 (isBounded_range_weightedCharFunRemainder t) }

/-- Coercing the bounded continuous weighted characteristic-function remainder to a function
recovers the pointwise formula, including its value at zero. -/
@[simp] theorem coe_weightedCharFunRemainderBCF (t : ℝ) :
    (weightedCharFunRemainderBCF t : ℝ → ℂ) = weightedCharFunRemainder t := rfl

/-- The centered exponential increment at real frequency `t`, divided by `x^2`.
At zero it takes the continuous extension value `-t^2 / 2`.
Integrating it against the square-weighted measure of a centered probability law with finite
second moment gives the characteristic function of that law minus one. -/
@[expose] def centeredQuadraticCharFunKernel (t : ℝ) : ℝ → ℂ :=
  fun x ↦
    if x = 0 then
      (-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ)
    else
      (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ)) /
        (((x : ℂ) ^ (2 : ℕ)))

/-- The centered quadratic kernel takes the Gaussian exponent value
`-t^2 / 2` at `0`. -/
theorem centeredQuadraticCharFunKernel_apply_zero (t : ℝ) :
    centeredQuadraticCharFunKernel t 0 = (-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ) := by
  -- Proof comment: this is the zero branch of the defining `if`.
  simp [centeredQuadraticCharFunKernel]

/-- Away from `0`, the centered quadratic kernel is the explicit
quadratic remainder `(exp(itx) - 1 - itx) / x^2`. -/
theorem centeredQuadraticCharFunKernel_apply_ne_zero
    (t x : ℝ) (hx : x ≠ 0) :
    centeredQuadraticCharFunKernel t x =
      (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ)) /
        (((x : ℂ) ^ (2 : ℕ))) := by
  -- Proof comment: away from the origin, the defining `if` collapses to the explicit formula.
  simp [centeredQuadraticCharFunKernel, hx]

/-- Multiplying the centered quadratic kernel by `x^2` recovers the
centered exponential increment exactly. -/
theorem centeredQuadraticCharFunKernel_mul_sq
    (t x : ℝ) :
    centeredQuadraticCharFunKernel t x * (((x : ℂ) ^ (2 : ℕ))) =
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ) := by
  by_cases hx : x = 0
  · -- Proof comment: at the origin both sides vanish because the quadratic factor kills the
    -- continuous extension value and the centered increment is zero.
    simp [centeredQuadraticCharFunKernel, hx]
  · -- Proof comment: away from `0`, the explicit denominator cancels against `x^2`.
    have hxC : ((x : ℂ)) ≠ 0 := by
      exact_mod_cast hx
    rw [centeredQuadraticCharFunKernel_apply_ne_zero (t := t) (x := x) hx]
    field_simp [pow_ne_zero 2 hxC]

/-- The quadratic Taylor polynomial of `exp ((((t * x : ℝ) : ℂ) * I))`
equals `1 + i t x - t² x² / 2`. -/
private lemma quadraticTaylorPolynomial_eval
    (t x : ℝ) :
    Complex.expMulITaylor 3 (t * x) =
        1 + (((t * x : ℝ) : ℂ) * Complex.I) - ((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ) := by
  -- Proof comment: expand the three Taylor terms `m = 0, 1, 2` once and freeze that normal form
  -- so the same identity applies to the quotient near zero.
  have hI : Complex.I * Complex.I = -(1 : ℂ) := by
    calc
      Complex.I * Complex.I = Complex.I ^ (2 : ℕ) := by simp [pow_two]
      _ = -(1 : ℂ) := Complex.I_sq
  have hI2 (z : ℂ) : Complex.I * (Complex.I * z) = -z := by
    calc
      Complex.I * (Complex.I * z) = (Complex.I * Complex.I) * z := by ring
      _ = -(1 : ℂ) * z := by rw [hI]
      _ = -z := by ring
  simp [Complex.expMulITaylor, Finset.sum_range_succ, pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm, sub_eq_add_neg]
  rw [hI2]

/-- Away from `0`, subtracting the origin value rewrites the centered
quadratic kernel as the third-order Taylor remainder divided by `x^2`. -/
private lemma centeredKernel_sub_zero_eq_remainder_div
    (t x : ℝ) (hx : x ≠ 0) :
    centeredQuadraticCharFunKernel t x - centeredQuadraticCharFunKernel t 0 =
      Complex.expMulIRemainder 3 (t * x) /
        (((x : ℂ) ^ (2 : ℕ))) := by
  have hxC : ((x : ℂ) ^ (2 : ℕ)) ≠ 0 := by
    exact pow_ne_zero 2 (by exact_mod_cast hx)
  have hTaylor :
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ) +
          (((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ)) =
        Complex.expMulIRemainder 3 (t * x) := by
    -- Proof comment: rewrite the truncated Taylor sum into the fixed polynomial normal form and
    -- then collect terms in the numerator.
    rw [Complex.expMulIRemainder,
      quadraticTaylorPolynomial_eval (t := t) (x := x),
      show Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) =
        Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) from congrArg Complex.exp (mul_comm _ _)]
    ring
  calc
    centeredQuadraticCharFunKernel t x - centeredQuadraticCharFunKernel t 0 =
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ)) /
            (((x : ℂ) ^ (2 : ℕ))) +
          ((t ^ (2 : ℕ) / 2 : ℝ) : ℂ) := by
            rw [centeredQuadraticCharFunKernel_apply_ne_zero (t := t) (x := x) hx,
              centeredQuadraticCharFunKernel_apply_zero]
            ring
    _ =
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ) +
            ((t ^ (2 : ℕ) / 2 : ℝ) : ℂ) * (((x : ℂ) ^ (2 : ℕ)))) /
          (((x : ℂ) ^ (2 : ℕ))) := by
            let a : ℂ :=
              Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ)
            let b : ℂ := ((x : ℂ) ^ (2 : ℕ))
            let c : ℂ := ((t ^ (2 : ℕ) / 2 : ℝ) : ℂ)
            change a / b + c = (a + c * b) / b
            rw [div_eq_mul_inv, div_eq_mul_inv, add_mul]
            congr 1
            calc
              c = c * (b * b⁻¹) := by simp [b, hxC]
              _ = c * b * b⁻¹ := by ring
    _ =
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ) +
            (((t ^ (2 : ℕ) * x ^ (2 : ℕ) / 2 : ℝ) : ℂ))) /
          (((x : ℂ) ^ (2 : ℕ))) := by
            simp [div_eq_mul_inv, pow_two, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm]
    _ = Complex.expMulIRemainder 3 (t * x) /
          (((x : ℂ) ^ (2 : ℕ))) := by
            rw [hTaylor]

/-- Near `0`, the centered quadratic kernel differs from its value at
`0` by at most a linear multiple of `|x|`. -/
private lemma norm_centeredKernel_sub_zero_le
    (t x : ℝ) (hx : x ≠ 0) :
    ‖centeredQuadraticCharFunKernel t x - centeredQuadraticCharFunKernel t 0‖ ≤
      |t| ^ (3 : ℕ) * |x| / 6 := by
  have hxC : ((x : ℂ) ^ (2 : ℕ)) ≠ 0 := by
    exact pow_ne_zero 2 (by exact_mod_cast hx)
  have hxabs : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hRemainder :
      ‖Complex.expMulIRemainder 3 (t * x)‖ ≤ |t * x| ^ (3 : ℕ) / 6 := by
    simpa only [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]] using
      Complex.norm_expMulIRemainder_le 3 (t * x)
  calc
    ‖centeredQuadraticCharFunKernel t x - centeredQuadraticCharFunKernel t 0‖ =
        ‖Complex.expMulIRemainder 3 (t * x) / (((x : ℂ) ^ (2 : ℕ)))‖ := by
          rw [centeredKernel_sub_zero_eq_remainder_div
            (t := t) (x := x) hx]
    _ = ‖Complex.expMulIRemainder 3 (t * x)‖ / ‖((x : ℂ) ^ (2 : ℕ))‖ := by
          rw [norm_div]
    _ ≤ (|t * x| ^ (3 : ℕ) / 6) / |x| ^ (2 : ℕ) := by
          have hNormDen : ‖((x : ℂ) ^ (2 : ℕ))‖ = |x| ^ (2 : ℕ) := by
            simp [Complex.norm_real, Real.norm_eq_abs]
          rw [hNormDen]
          gcongr
    _ = (|t| ^ (3 : ℕ) * |x| ^ (3 : ℕ) / 6) / |x| ^ (2 : ℕ) := by
          rw [abs_mul, mul_pow]
    _ = |t| ^ (3 : ℕ) * |x| / 6 := by
          field_simp [hxabs]

/-- The centered quadratic kernel is continuous on `ℝ`. -/
theorem continuous_centeredQuadraticCharFunKernel
    (t : ℝ) :
    Continuous (centeredQuadraticCharFunKernel t) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x = 0
  · -- Proof comment: the Taylor remainder estimate makes the quadratic kernel converge to its
    -- prescribed continuous extension at the origin.
    subst hx
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    by_cases ht : t = 0
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      simpa [centeredQuadraticCharFunKernel, ht, dist_eq_norm] using hε
    · have ht3pos : 0 < |t| ^ (3 : ℕ) / 6 := by
        have htnorm : 0 < |t| := abs_pos.mpr ht
        positivity
      have hδpos : 0 < ε / (|t| ^ (3 : ℕ) / 6) := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with y hy
      by_cases hy0 : y = 0
      · simpa [hy0, dist_eq_norm] using hε
      · have hbound :=
          norm_centeredKernel_sub_zero_le (t := t) (x := y) hy0
        have hyabs : |y| < ε / (|t| ^ (3 : ℕ) / 6) := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy
        calc
          dist (centeredQuadraticCharFunKernel t y) (centeredQuadraticCharFunKernel t 0) =
              ‖centeredQuadraticCharFunKernel t y - centeredQuadraticCharFunKernel t 0‖ := by
                simp [dist_eq_norm]
          _ ≤ |t| ^ (3 : ℕ) * |y| / 6 := hbound
          _ < |t| ^ (3 : ℕ) * (ε / (|t| ^ (3 : ℕ) / 6)) / 6 := by
                gcongr
          _ = ε := by
                field_simp [ht3pos.ne']
  · -- Proof comment: away from the origin, the kernel is the quotient of continuous functions
    -- with a nonvanishing denominator.
    have hdenom_ne : (((x : ℂ) ^ (2 : ℕ))) ≠ 0 := by
      exact pow_ne_zero 2 (by exact_mod_cast hx)
    have hEventually :
        centeredQuadraticCharFunKernel t =ᶠ[𝓝 x]
          fun y : ℝ ↦
            (Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * y : ℝ)) /
              (((y : ℂ) ^ (2 : ℕ))) := by
      filter_upwards [Metric.ball_mem_nhds x (half_pos (abs_pos.mpr hx))] with y hy
      have hy0 : y ≠ 0 := by
        have hdist : |y - x| < |x| / 2 := by
          simpa [Metric.mem_ball, Real.dist_eq] using hy
        intro hy0
        subst hy0
        have hxlt : |x| < |x| / 2 := by simpa [abs_sub_comm] using hdist
        linarith [abs_nonneg x]
      simp [centeredQuadraticCharFunKernel, hy0]
    have hnum :
        Continuous fun y : ℝ ↦
          Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * y : ℝ) := by
      fun_prop
    have hden : Continuous fun y : ℝ ↦ ((y : ℂ) ^ (2 : ℕ)) := by
      fun_prop
    exact (hnum.continuousAt.div hden.continuousAt hdenom_ne).congr hEventually.symm

/-- The range of the centered quadratic kernel is bounded. -/
private lemma isBounded_range_centeredQuadraticCharFunKernel
    (t : ℝ) :
    Bornology.IsBounded (Set.range (centeredQuadraticCharFunKernel t)) := by
  -- Proof comment: continuity bounds the kernel on the compact core `[-1,1]`, while outside that
  -- core the explicit denominator gives a uniform `O(1)` bound.
  obtain ⟨Ccore, hcore⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (f := centeredQuadraticCharFunKernel t)
      (continuous_centeredQuadraticCharFunKernel (t := t)).continuousOn
  refine (isBounded_iff_forall_norm_le).2 ?_
  refine ⟨max Ccore (2 + |t|), ?_⟩
  intro z hz
  rcases hz with ⟨x, rfl⟩
  by_cases hx : |x| ≤ 1
  · have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      simpa [abs_le] using hx
    exact (hcore x hx_mem).trans (le_max_left _ _)
  · have hx1 : 1 ≤ |x| := by linarith
    by_cases hx0 : x = 0
    · exfalso
      have hnot : ¬ (1 ≤ (0 : ℝ)) := by norm_num
      exact hnot (by simpa [hx0] using hx1)
    · rw [centeredQuadraticCharFunKernel_apply_ne_zero (t := t) (x := x) hx0]
      have hexp : ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
        calc
          ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1‖ ≤
              ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := by
                simpa using norm_sub_le (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) (1 : ℂ)
          _ = 2 := by
                rw [show ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ = 1 by
                  simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (t * x)]
                norm_num
      have hlin : ‖Complex.I * (t * x : ℝ)‖ ≤ |t| * |x| := by
        simp [Complex.norm_I, Real.norm_eq_abs]
      have hxnorm : ‖((x : ℂ) ^ (2 : ℕ))‖ = |x| ^ (2 : ℕ) := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      have hxabs0 : |x| ≠ 0 := abs_ne_zero.mpr hx0
      have hnum2 :
          ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ)‖ ≤
            2 + |t| * |x| := by
        calc
          ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ)‖ ≤
              ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1‖ + ‖Complex.I * (t * x : ℝ)‖ := by
                exact norm_sub_le _ _
          _ ≤ 2 + |t| * |x| := by nlinarith
      calc
        ‖(Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ)) /
            (((x : ℂ) ^ (2 : ℕ)))‖
            = ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (t * x : ℝ)‖ /
                ‖((x : ℂ) ^ (2 : ℕ))‖ := by
                  rw [norm_div]
        _ ≤ (2 + |t| * |x|) / (|x| ^ (2 : ℕ)) := by
              rw [hxnorm]
              gcongr
        _ = 2 / (|x| ^ (2 : ℕ)) + |t| / |x| := by
              field_simp [hxabs0]
        _ ≤ 2 + |t| := by
              have hx_sq : 1 ≤ |x| ^ (2 : ℕ) := by nlinarith
              have htwo : 2 / (|x| ^ (2 : ℕ)) ≤ 2 := by
                have hpos : 0 < |x| ^ (2 : ℕ) := by positivity
                rw [div_le_iff₀ hpos]
                nlinarith
              have hdivt : |t| / |x| ≤ |t| := by
                have hpos1 : (0 : ℝ) < 1 := by positivity
                have hInv : 1 / |x| ≤ 1 := by
                  simpa using (one_div_le_one_div_of_le hpos1 hx1)
                calc
                  |t| / |x| = |t| * (1 / |x|) := by ring
                  _ ≤ |t| * 1 := by
                        gcongr
                  _ = |t| := by ring
              linarith
        _ ≤ max Ccore (2 + |t|) := le_max_right _ _

/-- The centered quadratic kernel at real frequency `t` as a bounded continuous function. -/
def centeredQuadraticCharFunKernelBCF (t : ℝ) : BoundedContinuousFunction ℝ ℂ :=
  { toContinuousMap := ⟨centeredQuadraticCharFunKernel t,
      continuous_centeredQuadraticCharFunKernel (t := t)⟩
    map_bounded' := Metric.isBounded_range_iff.1
      (isBounded_range_centeredQuadraticCharFunKernel (t := t)) }

/-- Coercing the bundled centered quadratic kernel recovers the explicit
function. -/
@[simp] theorem coe_centeredQuadraticCharFunKernelBCF (t : ℝ) :
    (centeredQuadraticCharFunKernelBCF t : ℝ → ℂ) = centeredQuadraticCharFunKernel t := by
  unfold centeredQuadraticCharFunKernelBCF
  rfl

end

end ProbabilityTheory
