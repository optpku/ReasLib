/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A squared oscillatory function

The function `Real.oscillatorySquared` is `(x * sin (1 / x)) ^ 2`. It has a
global minimum and derivative zero at the origin. Along two positive sequences
approaching zero, its derivative tends to `-1` and `1`, respectively. Thus the
derivative is discontinuous at zero and takes both signs in every neighborhood
of zero.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 4.2.
-/

open Set Filter
open scoped Topology
namespace Real

/-- The square of the product of a real number and the sine of its reciprocal. -/
@[expose] public noncomputable def oscillatorySquared (x : ℝ) : ℝ :=
  (x * Real.sin x⁻¹) ^ 2

/-- The absolute value of the squared oscillating function is bounded by the square of its argument. -/
public lemma oscillatorySquared_abs_le_square (x : ℝ) :
    |oscillatorySquared x| ≤ x ^ 2 := by
  classical
  have hbound :
      |x * Real.sin x⁻¹| ≤ |x| := by
    have := Real.abs_sin_le_one x⁻¹
    simpa [abs_mul, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left this (abs_nonneg x)
  have hxle :
      (x * Real.sin x⁻¹) ^ 2 ≤ x ^ 2 := by
    simpa [pow_two, sq_abs] using (sq_le_sq.mpr hbound)
  have hnonneg :
      0 ≤ (x * Real.sin x⁻¹) ^ 2 := sq_nonneg _
  simpa [oscillatorySquared, abs_of_nonneg hnonneg] using hxle

/-- The squared oscillating function has derivative zero at the origin. -/
public lemma hasDerivAt_oscillatorySquared_zero :
    HasDerivAt oscillatorySquared 0 0 := by
  classical
  have hsmall :
      (fun x : ℝ => oscillatorySquared x) =o[𝓝 0] fun x => x := by
    refine (Asymptotics.isLittleO_iff.2 ?_)
    intro ε hε
    have hball :
        {x : ℝ | |x| < ε} ∈ 𝓝 (0 : ℝ) := by
      simpa [Metric.ball, Real.dist_eq, sub_eq_add_neg] using
        Metric.ball_mem_nhds (0 : ℝ) hε
    refine Filter.mem_of_superset hball ?_
    intro x hxlt
    have hxabs : |x| < ε := hxlt
    have hxle : |x| ≤ ε := le_of_lt hxabs
    have hxnonneg : 0 ≤ |x| := abs_nonneg _
    have hx_sq :
        |x| ^ 2 ≤ ε * |x| := by
      have hxmul :=
        mul_le_mul_of_nonneg_left hxle hxnonneg
      simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hxmul
    have hosc :
        |oscillatorySquared x| ≤ |x| ^ 2 := by
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      simpa [hsq] using oscillatorySquared_abs_le_square x
    exact le_trans hosc hx_sq
  refine
    (hasDerivAt_iff_isLittleO (f := oscillatorySquared) (f' := 0) (x := 0)).2 ?_
  simpa [oscillatorySquared, sub_eq_add_neg] using hsmall

/-- At a nonzero point, the squared oscillating function has derivative
`2 * sin x⁻¹ * (x * sin x⁻¹ - cos x⁻¹)`. -/
public lemma hasDerivAt_oscillatorySquared_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt oscillatorySquared
      (2 * Real.sin x⁻¹ *
        (x * Real.sin x⁻¹ - Real.cos x⁻¹)) x := by
  classical
  have h_inv :
      HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := by
    simpa using hasDerivAt_inv (x := x) hx
  have h_sin :
      HasDerivAt (fun y : ℝ => Real.sin y⁻¹)
        (-Real.cos x⁻¹ / x ^ 2) x := by
    have := (Real.hasDerivAt_sin x⁻¹).comp x h_inv
    simpa [Function.comp, div_eq_mul_inv, pow_two, mul_comm, mul_left_comm,
      mul_assoc] using! this
  have h_mul :
      HasDerivAt (fun y : ℝ => y * Real.sin y⁻¹)
        (Real.sin x⁻¹ - Real.cos x⁻¹ / x) x := by
    have h_id := hasDerivAt_id x
    have hx' : x ≠ 0 := hx
    have := h_id.mul h_sin
    simpa [Function.comp, div_eq_mul_inv, pow_two, mul_comm, mul_left_comm,
      mul_assoc, sub_eq_add_neg, hx'] using! this
  have h_pow :
      HasDerivAt (fun y : ℝ => (y * Real.sin y⁻¹) ^ 2)
        (2 * (x * Real.sin x⁻¹) *
          (Real.sin x⁻¹ - Real.cos x⁻¹ / x)) x := by
    simpa using! (h_mul.pow 2)
  have hmain :
      2 * (x * Real.sin x⁻¹) *
          (Real.sin x⁻¹ - Real.cos x⁻¹ / x) =
        2 * Real.sin x⁻¹ *
          (x * Real.sin x⁻¹ - Real.cos x⁻¹) := by
    have hx' : x ≠ 0 := hx
    have hfirst :
        2 * (x * Real.sin x⁻¹) * Real.sin x⁻¹ =
          2 * Real.sin x⁻¹ * (x * Real.sin x⁻¹) := by
      simp [mul_comm, mul_left_comm]
    have hsecond :
        2 * (x * Real.sin x⁻¹) * (Real.cos x⁻¹ / x) =
          2 * Real.sin x⁻¹ * Real.cos x⁻¹ := by
      simp [div_eq_mul_inv, hx', mul_comm, mul_left_comm, mul_assoc]
    calc
      2 * (x * Real.sin x⁻¹) *
          (Real.sin x⁻¹ - Real.cos x⁻¹ / x)
          = 2 * (x * Real.sin x⁻¹) * Real.sin x⁻¹ -
              2 * (x * Real.sin x⁻¹) * (Real.cos x⁻¹ / x) := by
                simp [mul_sub]
      _ = 2 * Real.sin x⁻¹ * (x * Real.sin x⁻¹) -
            2 * Real.sin x⁻¹ * Real.cos x⁻¹ := by
          simp [hfirst, hsecond]
      _ = 2 * Real.sin x⁻¹ *
            (x * Real.sin x⁻¹ - Real.cos x⁻¹) := by
          simp [mul_sub, mul_comm, mul_left_comm]
  have hfinal :
      HasDerivAt (fun y : ℝ => (y * Real.sin y⁻¹) ^ 2)
        (2 * Real.sin x⁻¹ *
          (x * Real.sin x⁻¹ - Real.cos x⁻¹)) x :=
    by simpa [hmain] using h_pow
  simpa [oscillatorySquared] using! hfinal

/-- The squared oscillating function is differentiable on the real line. -/
public lemma differentiable_oscillatorySquared : Differentiable ℝ oscillatorySquared := by
  classical
  intro x
  by_cases hx : x = 0
  · simpa [hx] using
      hasDerivAt_oscillatorySquared_zero.differentiableAt
  · exact
      (hasDerivAt_oscillatorySquared_of_ne_zero hx).differentiableAt

/-- The ordinary derivative of the squared oscillating function at a nonzero point
is `2 * sin x⁻¹ * (x * sin x⁻¹ - cos x⁻¹)`. -/
public lemma deriv_oscillatorySquared_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv oscillatorySquared x =
      2 * Real.sin x⁻¹ * (x * Real.sin x⁻¹ - Real.cos x⁻¹) := by
  classical
  simpa using
    (hasDerivAt_oscillatorySquared_of_ne_zero hx).deriv

/-- The ordinary derivative of the squared oscillating function at zero is zero. -/
public lemma deriv_oscillatorySquared_at_zero : deriv oscillatorySquared 0 = 0 := by
  simpa using
    hasDerivAt_oscillatorySquared_zero.deriv

/-- The squared oscillating function attains a global minimum at zero. -/
public lemma oscillatorySquared_isGlobalMin : IsMinOn oscillatorySquared Set.univ 0 := by
  intro x _
  have hnonneg :
      0 ≤ oscillatorySquared x := by
    simpa [oscillatorySquared] using
      (sq_nonneg (x * Real.sin x⁻¹))
  simpa [oscillatorySquared] using hnonneg

/-- The reciprocals of the angles `π / 4 + n * (2 * π)`. -/
@[expose] public noncomputable def oscSeq₁ (n : ℕ) : ℝ :=
  1 / (Real.pi / 4 + (n : ℝ) * (2 * Real.pi))

/-- The reciprocals of the angles `3 * π / 4 + n * (2 * π)`. -/
@[expose] public noncomputable def oscSeq₂ (n : ℕ) : ℝ :=
  1 / (3 * Real.pi / 4 + (n : ℝ) * (2 * Real.pi))

/-- Every reciprocal angle in the first sample sequence is positive. -/
public lemma oscSeq₁_pos (n : ℕ) : 0 < oscSeq₁ n := by
  have hden :
      0 < Real.pi / 4 + (n : ℝ) * (2 * Real.pi) := by
    have hx :
        0 ≤ (n : ℝ) * (2 * Real.pi) :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    exact add_pos_of_pos_of_nonneg (by positivity) hx
  simpa [oscSeq₁] using one_div_pos.mpr hden

/-- Every reciprocal angle in the second sample sequence is positive. -/
public lemma oscSeq₂_pos (n : ℕ) : 0 < oscSeq₂ n := by
  have hden :
      0 < 3 * Real.pi / 4 + (n : ℝ) * (2 * Real.pi) := by
    have hx :
        0 ≤ (n : ℝ) * (2 * Real.pi) :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    exact add_pos_of_pos_of_nonneg (by positivity) hx
  simpa [oscSeq₂] using one_div_pos.mpr hden

/-- The reciprocals of `π / 4 + n * (2 * π)` tend to zero. -/
public lemma oscSeq₁_tendsto_zero :
    Tendsto oscSeq₁ atTop (𝓝 (0 : ℝ)) := by
  have hden :
      Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi) + Real.pi / 4)
        atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_const (by positivity : 0 < 2 * Real.pi))
  have hInv :
      Tendsto (fun n : ℕ => ((n : ℝ) * (2 * Real.pi) + Real.pi / 4)⁻¹)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hden
  have hfun :
      (fun n : ℕ =>
        ((n : ℝ) * (2 * Real.pi) + Real.pi / 4)⁻¹) = oscSeq₁ := by
    funext n
    simp [oscSeq₁, add_comm, one_div]
  simpa [hfun] using hInv

/-- The reciprocals of `3 * π / 4 + n * (2 * π)` tend to zero. -/
public lemma oscSeq₂_tendsto_zero :
    Tendsto oscSeq₂ atTop (𝓝 (0 : ℝ)) := by
  have hden :
      Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi) + 3 * Real.pi / 4)
        atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_const (by positivity : 0 < 2 * Real.pi))
  have hInv :
      Tendsto (fun n : ℕ => ((n : ℝ) * (2 * Real.pi) + 3 * Real.pi / 4)⁻¹)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hden
  have hfun :
      (fun n : ℕ =>
        ((n : ℝ) * (2 * Real.pi) + 3 * Real.pi / 4)⁻¹) = oscSeq₂ := by
    funext n
    simp [oscSeq₂, add_comm, one_div]
  simpa [hfun] using hInv

/-- The sine of the reciprocal of each first sample is `√2 / 2`. -/
public lemma sin_inv_oscSeq₁ (n : ℕ) :
    Real.sin (oscSeq₁ n)⁻¹ = Real.sqrt 2 / 2 := by
  have :=
    Real.sin_add_int_mul_two_pi (Real.pi / 4) (n : ℤ)
  simpa [oscSeq₁, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div,
    Real.sin_pi_div_four] using this

/-- The cosine of the reciprocal of each first sample is `√2 / 2`. -/
public lemma cos_inv_oscSeq₁ (n : ℕ) :
    Real.cos (oscSeq₁ n)⁻¹ = Real.sqrt 2 / 2 := by
  have :=
    Real.cos_add_int_mul_two_pi (Real.pi / 4) (n : ℤ)
  simpa [oscSeq₁, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div,
    Real.cos_pi_div_four] using this

/-- The sine of the reciprocal of each second sample is `√2 / 2`. -/
public lemma sin_inv_oscSeq₂ (n : ℕ) :
    Real.sin (oscSeq₂ n)⁻¹ = Real.sqrt 2 / 2 := by
  have hsin_base :
      Real.sin (oscSeq₂ n)⁻¹ = Real.sin (3 * Real.pi / 4) := by
    simpa [oscSeq₂, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div]
      using Real.sin_add_int_mul_two_pi (3 * Real.pi / 4) (n : ℤ)
  have hval :
      Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    calc
      Real.sin (3 * Real.pi / 4)
          = Real.sin (Real.pi / 4) := by
              simp [this, Real.sin_pi_sub]
      _ = Real.sqrt 2 / 2 := by
        simp [Real.sin_pi_div_four]
  exact hsin_base.trans hval

/-- At the reciprocal of each second sample, cosine equals the negative of sine. -/
public lemma cos_inv_oscSeq₂ (n : ℕ) :
    Real.cos (oscSeq₂ n)⁻¹ = -Real.sin (oscSeq₂ n)⁻¹ := by
  have hcos_base :
      Real.cos (oscSeq₂ n)⁻¹ = Real.cos (3 * Real.pi / 4) := by
    simpa [oscSeq₂, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div]
      using Real.cos_add_int_mul_two_pi (3 * Real.pi / 4) (n : ℤ)
  have hsin_base :
      Real.sin (oscSeq₂ n)⁻¹ = Real.sin (3 * Real.pi / 4) := by
    simpa [oscSeq₂, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div]
      using Real.sin_add_int_mul_two_pi (3 * Real.pi / 4) (n : ℤ)
  have hval :
      Real.cos (3 * Real.pi / 4) = -Real.sin (3 * Real.pi / 4) := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    calc
      Real.cos (3 * Real.pi / 4)
          = -Real.cos (Real.pi / 4) := by
              simp [this, Real.cos_pi_sub]
      _ = -Real.sin (Real.pi / 4) := by
        simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
      _ = -Real.sin (3 * Real.pi / 4) := by
        simp [this, Real.sin_pi_sub]
  have hsin_neg :
      -Real.sin (3 * Real.pi / 4) = -Real.sin (oscSeq₂ n)⁻¹ :=
    congrArg (fun t => -t) hsin_base.symm
  exact hcos_base.trans (hval.trans hsin_neg)

/-- The derivative of the squared oscillating function at each first sample
is that sample minus one. -/
public lemma deriv_oscillatorySquared_oscSeq₁ (n : ℕ) :
    deriv oscillatorySquared (oscSeq₁ n) = oscSeq₁ n - 1 := by
  classical
  have hneq : oscSeq₁ n ≠ 0 := ne_of_gt (oscSeq₁_pos n)
  have hderiv :=
    deriv_oscillatorySquared_of_ne_zero hneq
  have hsin :
      Real.sin (oscSeq₁ n)⁻¹ = Real.cos (oscSeq₁ n)⁻¹ := by
    simp [sin_inv_oscSeq₁, cos_inv_oscSeq₁]
  have hsq :
      2 * Real.sin (oscSeq₁ n)⁻¹ ^ 2 = (1 : ℝ) := by
    simpa [hsin, two_mul] using
      Real.sin_sq_add_cos_sq (oscSeq₁ n)⁻¹
  have hmain :
      2 * Real.sin (oscSeq₁ n)⁻¹ *
          (oscSeq₁ n * Real.sin (oscSeq₁ n)⁻¹ -
            Real.cos (oscSeq₁ n)⁻¹) =
        (2 * Real.sin (oscSeq₁ n)⁻¹ ^ 2) *
          (oscSeq₁ n - 1) := by
    have hdiff :
        oscSeq₁ n * Real.sin (oscSeq₁ n)⁻¹ -
            Real.cos (oscSeq₁ n)⁻¹ =
          Real.sin (oscSeq₁ n)⁻¹ * (oscSeq₁ n - 1) := by
      have hcalc :
          Real.sin (oscSeq₁ n)⁻¹ * (oscSeq₁ n - 1) =
            oscSeq₁ n * Real.sin (oscSeq₁ n)⁻¹ -
              Real.sin (oscSeq₁ n)⁻¹ := by
        ring
      simpa [hsin] using hcalc.symm
    calc
      2 * Real.sin (oscSeq₁ n)⁻¹ *
          (oscSeq₁ n * Real.sin (oscSeq₁ n)⁻¹ -
            Real.cos (oscSeq₁ n)⁻¹)
          = 2 * Real.sin (oscSeq₁ n)⁻¹ *
              (Real.sin (oscSeq₁ n)⁻¹ * (oscSeq₁ n - 1)) := by
                simp [hdiff]
      _ = (2 * Real.sin (oscSeq₁ n)⁻¹ ^ 2) *
            (oscSeq₁ n - 1) := by
          simp [pow_two, mul_comm, mul_left_comm]
  have hxval :
      deriv oscillatorySquared (oscSeq₁ n) =
        (2 * Real.sin (oscSeq₁ n)⁻¹ ^ 2) *
          (oscSeq₁ n - 1) := by
    simpa [hmain] using hderiv
  simp [hxval, hsq]

/-- The derivative of the squared oscillating function at each second sample
is that sample plus one. -/
public lemma deriv_oscillatorySquared_oscSeq₂ (n : ℕ) :
    deriv oscillatorySquared (oscSeq₂ n) = oscSeq₂ n + 1 := by
  classical
  have hneq : oscSeq₂ n ≠ 0 := ne_of_gt (oscSeq₂_pos n)
  have hderiv :=
    deriv_oscillatorySquared_of_ne_zero hneq
  have hcos :
      Real.cos (oscSeq₂ n)⁻¹ = -Real.sin (oscSeq₂ n)⁻¹ := cos_inv_oscSeq₂ n
  have hsq :
      2 * Real.sin (oscSeq₂ n)⁻¹ ^ 2 = (1 : ℝ) := by
    simpa [hcos, two_mul] using
      Real.sin_sq_add_cos_sq (oscSeq₂ n)⁻¹
  have hmain :
      2 * Real.sin (oscSeq₂ n)⁻¹ *
          (oscSeq₂ n * Real.sin (oscSeq₂ n)⁻¹ -
            Real.cos (oscSeq₂ n)⁻¹) =
        (2 * Real.sin (oscSeq₂ n)⁻¹ ^ 2) *
          (oscSeq₂ n + 1) := by
    have hdiff :
        oscSeq₂ n * Real.sin (oscSeq₂ n)⁻¹ -
            Real.cos (oscSeq₂ n)⁻¹ =
          Real.sin (oscSeq₂ n)⁻¹ * (oscSeq₂ n + 1) := by
      have hcalc :
          Real.sin (oscSeq₂ n)⁻¹ * (oscSeq₂ n + 1) =
            oscSeq₂ n * Real.sin (oscSeq₂ n)⁻¹ +
              Real.sin (oscSeq₂ n)⁻¹ := by
        ring
      simpa [hcos, sub_eq_add_neg, add_comm] using hcalc.symm
    calc
      2 * Real.sin (oscSeq₂ n)⁻¹ *
          (oscSeq₂ n * Real.sin (oscSeq₂ n)⁻¹ -
            Real.cos (oscSeq₂ n)⁻¹)
          = 2 * Real.sin (oscSeq₂ n)⁻¹ *
              (Real.sin (oscSeq₂ n)⁻¹ * (oscSeq₂ n + 1)) := by
                simp [hdiff]
      _ = (2 * Real.sin (oscSeq₂ n)⁻¹ ^ 2) *
            (oscSeq₂ n + 1) := by
          simp [pow_two, mul_comm, mul_left_comm]
  have hxval :
      deriv oscillatorySquared (oscSeq₂ n) =
        (2 * Real.sin (oscSeq₂ n)⁻¹ ^ 2) *
          (oscSeq₂ n + 1) := by
    simpa [hmain] using hderiv
  simp [hxval, hsq]

/-- The derivative of the squared oscillating function is not continuous at zero. -/
public lemma deriv_oscillatorySquared_not_continuous_at_zero :
    ¬ ContinuousAt (fun x => deriv oscillatorySquared x) 0 := by
  classical
  intro hcont
  have hzero :
      deriv oscillatorySquared 0 = 0 :=
    deriv_oscillatorySquared_at_zero
  have hlim₀ :
      Tendsto (fun n => deriv oscillatorySquared (oscSeq₁ n))
        atTop (𝓝 (deriv oscillatorySquared 0)) :=
    (hcont.tendsto).comp oscSeq₁_tendsto_zero
  have hlim_neg :
      Tendsto (fun n => deriv oscillatorySquared (oscSeq₁ n))
        atTop (𝓝 (-1 : ℝ)) := by
    have hsub :
        Tendsto (fun n : ℕ => oscSeq₁ n - 1) atTop (𝓝 ((0 : ℝ) - 1)) :=
      oscSeq₁_tendsto_zero.sub tendsto_const_nhds
    convert hsub using 1
    · ext n
      simp [deriv_oscillatorySquared_oscSeq₁]
    · simp
  have hcontr :
      deriv oscillatorySquared 0 = -1 :=
    tendsto_nhds_unique hlim₀ hlim_neg
  have : (0 : ℝ) = -1 := by
    calc
      (0 : ℝ)
          = deriv oscillatorySquared 0 := by simp [hzero]
      _ = -1 := hcontr
  norm_num at this

/-- Every positive-radius symmetric neighborhood of zero contains a point where
the squared oscillating function has negative derivative and a point where it has positive derivative. -/
public lemma deriv_oscillatorySquared_sign_changes :
    ∀ ε > 0, ∃ x₁ x₂,
      x₁ ∈ Set.Ioo (-ε) ε ∧ x₂ ∈ Set.Ioo (-ε) ε ∧
      deriv oscillatorySquared x₁ < 0 ∧ deriv oscillatorySquared x₂ > 0 := by
  classical
  intro ε hε
  have hpos : 0 < min ε (1 : ℝ) := lt_min hε (by norm_num)
  have hx_small :
      ∀ᶠ n in Filter.atTop,
        |oscSeq₁ n| < min ε (1 : ℝ) := by
    have :=
      (oscSeq₁_tendsto_zero.eventually
        (Metric.ball_mem_nhds (0 : ℝ) hpos))
    simpa [Real.dist_eq] using this
  have hy_small :
      ∀ᶠ n in Filter.atTop,
        |oscSeq₂ n| < ε := by
    have :=
      (oscSeq₂_tendsto_zero.eventually
        (Metric.ball_mem_nhds (0 : ℝ) hε))
    simpa [Real.dist_eq] using this
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hx_small
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hy_small
  have hx_bound :
      |oscSeq₁ N₁| < min ε (1 : ℝ) :=
    hN₁ N₁ le_rfl
  have hy_bound :
      |oscSeq₂ N₂| < ε :=
    hN₂ N₂ le_rfl
  have hxpos : 0 < oscSeq₁ N₁ := oscSeq₁_pos N₁
  have hypos : 0 < oscSeq₂ N₂ := oscSeq₂_pos N₂
  have habs₁ : |oscSeq₁ N₁| = oscSeq₁ N₁ :=
    abs_of_nonneg (le_of_lt hxpos)
  have habs₂ : |oscSeq₂ N₂| = oscSeq₂ N₂ :=
    abs_of_nonneg (le_of_lt hypos)
  refine
    ⟨oscSeq₁ N₁, oscSeq₂ N₂, ?_, ?_, ?_, ?_⟩
  · have hxlt :
        oscSeq₁ N₁ < ε :=
      lt_of_lt_of_le (by simpa [habs₁] using hx_bound) (min_le_left _ _)
    exact ⟨(neg_lt_zero.mpr hε).trans hxpos, hxlt⟩
  · have hylt :
        oscSeq₂ N₂ < ε := by simpa [habs₂] using hy_bound
    exact ⟨(neg_lt_zero.mpr hε).trans hypos, hylt⟩
  · have hxlt :
        oscSeq₁ N₁ < 1 :=
      lt_of_lt_of_le (by simpa [habs₁] using hx_bound) (min_le_right _ _)
    have hxneg :
        oscSeq₁ N₁ - 1 < 0 :=
      sub_neg.mpr hxlt
    simpa [deriv_oscillatorySquared_oscSeq₁] using hxneg
  · have hypos' :
        0 < oscSeq₂ N₂ + 1 :=
      add_pos_of_pos_of_nonneg hypos (by norm_num)
    simpa [deriv_oscillatorySquared_oscSeq₂] using hypos'


end Real
