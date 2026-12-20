/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Calculus.Gradient.SMul
import ReasLib.Analysis.Calculus.Gradient.Add
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Gradients of squared norms and operator quadratic-affine functions -/
public section
noncomputable section
open InnerProductSpace

/-- A scaled squared distance has the expected gradient in a real Hilbert space. -/
theorem hasGradientAt_const_mul_norm_sub_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) (a x : E) :
    HasGradientAt (fun y ↦ c * ‖y - a‖ ^ 2) ((2 * c) • (x - a)) x := by
  have hsq : HasGradientAt (fun y : E ↦ ‖y - a‖ ^ 2) ((2 : ℝ) • (x - a)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert! (hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const a) using 1
    ext y
    simp [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, two_mul]
  simpa [smul_smul, mul_comm] using hsq.const_mul c

@[expose] public section

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `f` has gradient `g` at `x`, then the quadratic shift
`z ↦ f z - (c / 2) * ‖z‖ ^ 2` has gradient `g - c • x` there. -/
theorem hasGradientAt_sub_half_mul_norm_sq {f : E → ℝ} {c : ℝ} {x g : E}
    (hf : HasGradientAt f g x) :
    HasGradientAt (fun z ↦ f z - (c / 2) * ‖z‖ ^ (2 : ℕ)) (g - c • x) x := by
  have hc : 2 * (c / 2) = c := by ring
  have hquad : HasGradientAt (fun z : E ↦ (c / 2) * ‖z‖ ^ (2 : ℕ)) (c • x) x := by
    simpa only [sub_zero, hc] using hasGradientAt_const_mul_norm_sub_sq (c / 2) (0 : E) x
  exact hf.sub hquad

/-- The half squared norm `x ↦ ‖x‖² / 2` has gradient witness `x` at every point of a complete
real inner product space. -/
theorem hasGradientAt_half_squared_norm_div_two (x : E) :
    HasGradientAt (fun y : E ↦ ‖y‖ ^ 2 / 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1 / 2 : ℝ) using 1
  · ext y
    simp [Pi.smul_apply, div_eq_mul_inv, mul_comm]
  · ext y
    simp [InnerProductSpace.toDual_apply_apply]

/-- The gradient of the half squared norm on a complete real inner product space is the identity.
-/
@[simp] theorem gradient_half_squared_norm_div_two (x : E) :
    ∇ (fun y : E ↦ ‖y‖ ^ 2 / 2) x = x :=
  (hasGradientAt_half_squared_norm_div_two x).gradient

/-- The negative half squared norm has gradient `-x` at every point of a complete real inner
product space. -/
theorem hasGradientAt_negative_half_norm_sq (x : E) :
    HasGradientAt (fun y : E ↦ -(‖y‖ ^ 2 / 2)) (-x) x := by
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, smul_eq_mul] using
    (hasGradientAt_const_mul_norm_sub_sq (E := E) (-(1 / 2 : ℝ)) 0 x)

/-- The gradient of the negative half squared norm is the negation map. -/
@[simp] theorem gradient_negative_half_norm_sq (x : E) :
    ∇ (fun y : E ↦ -(‖y‖ ^ 2 / 2)) x = -x :=
  (hasGradientAt_negative_half_norm_sq x).gradient

namespace ContinuousLinearMap

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic-affine functional associated with a bounded linear operator `L` and a vector
`u`. -/
def quadraticAffine (L : H →L[ℝ] H) (u : H) : H → ℝ :=
  fun y ↦ ⟪L y, y⟫_ℝ - ⟪y, u⟫_ℝ

-- Proof sketch: unfold `quadraticAffine`.
/-- Evaluating `quadraticAffine L u` gives its defining inner-product formula. -/
@[simp]
theorem quadraticAffine_apply (L : H →L[ℝ] H) (u y : H) :
    quadraticAffine L u y = ⟪L y, y⟫_ℝ - ⟪y, u⟫_ℝ := by
  -- This is exactly the definition of the quadratic-affine functional.
  rfl

-- Proof sketch: combine the explicit derivatives of the quadratic and affine terms.
/-- The quadratic-affine functional associated with `L` and `u` is twice Fréchet differentiable. -/
theorem quadraticAffine_contDiff_two
    (L : H →L[ℝ] H) (u : H) :
    ContDiff ℝ 2 (quadraticAffine L u) := by
  -- Build smoothness directly from the explicit formula as a difference of smooth inner products.
  have h_quad : ContDiff ℝ 2 (fun y : H ↦ ⟪L y, y⟫_ℝ) := by
    exact L.contDiff.inner ℝ (contDiff_id : ContDiff ℝ 2 (fun y : H ↦ y))
  have h_lin : ContDiff ℝ 2 (fun y : H ↦ ⟪y, u⟫_ℝ) := by
    exact (contDiff_id : ContDiff ℝ 2 (fun y : H ↦ y)).inner ℝ
      (contDiff_const : ContDiff ℝ 2 (fun _ : H ↦ u))
  exact h_quad.sub h_lin

section

variable [CompleteSpace H]

/-- The quadratic form `y ↦ ⟪L y, y⟫` has derivative represented by
`(L + L†) x`. -/
private lemma quadraticForm_hasFDerivAt
    (L : H →L[ℝ] H) (x : H) :
    HasFDerivAt (fun y : H ↦ ⟪L y, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ H ((L + L.adjoint) x)) x := by
  -- Differentiate the two inner-product entries and then rewrite the mixed term using the adjoint.
  have h_quad : HasFDerivAt (fun y : H ↦ ⟪L y, y⟫_ℝ)
      ((fderivInnerCLM ℝ (L x, x)).comp (L.prod (ContinuousLinearMap.id ℝ H))) x := by
    exact (L.hasFDerivAt (x := x)).inner ℝ (ContinuousLinearMap.id ℝ H).hasFDerivAt
  have hRiesz :
      (InnerProductSpace.toDual ℝ H ((L + L.adjoint) x) : H →L[ℝ] ℝ) =
        (fderivInnerCLM ℝ (L x, x)).comp (L.prod (ContinuousLinearMap.id ℝ H)) := by
    ext h
    simp only [fderivInnerCLM_apply, prod_apply, comp_apply, id_apply, add_apply,
      InnerProductSpace.toDual_apply_apply, inner_add_left, adjoint_inner_left]
    rw [real_inner_comm x (L h)]
  rw [hRiesz]
  exact h_quad

/-- The linear functional `y ↦ ⟪y, u⟫` has derivative represented by
`u`. -/
private lemma inner_right_hasFDerivAt
    (u x : H) :
    HasFDerivAt (fun y : H ↦ ⟪y, u⟫_ℝ)
      (InnerProductSpace.toDual ℝ H u) x := by
  -- Only the first inner-product entry varies, so the derivative is the corresponding linear form.
  have hfun : (fun y : H ↦ ⟪y, u⟫_ℝ) = (InnerProductSpace.toDual ℝ H u : H → ℝ) := by
    funext y
    exact real_inner_comm u y
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ H u : H →L[ℝ] ℝ).hasFDerivAt

-- Proof sketch: expand `quadraticAffine`, use bilinearity of the inner product, and
-- identify the linear part with the Riesz representative `(L + L.adjoint) x - u`.
/-- The Fréchet derivative of `y ↦ ⟪L y, y⟫_ℝ - ⟪y, u⟫_ℝ` at `x` is the linear form
represented by `(L + L.adjoint) x - u`. -/
theorem quadraticAffine_hasFDerivAt
    (L : H →L[ℝ] H) (u x : H) :
    HasFDerivAt (quadraticAffine L u)
      (InnerProductSpace.toDual ℝ H (((L + L.adjoint) x) - u)) x := by
  -- Differentiate the quadratic and linear pieces separately, then identify the resulting linear form.
  have h_quad := quadraticForm_hasFDerivAt L x
  have h_lin := inner_right_hasFDerivAt u x
  rw [map_sub]
  exact h_quad.sub h_lin

/-- The quadratic-affine functional `y ↦ ⟪L y, y⟫_ℝ - ⟪y, u⟫_ℝ` has gradient
`(L + L.adjoint) x - u` at every point `x`. -/
theorem quadraticAffine_hasGradientAt
    (L : H →L[ℝ] H) (u x : H) :
    HasGradientAt (quadraticAffine L u)
      ((L + L.adjoint) x - u) x := by
  exact (hasGradientAt_iff_hasFDerivAt).2 (quadraticAffine_hasFDerivAt L u x)

-- Proof sketch: apply `gradient_eq` to the pointwise gradient formula.
/-- The gradient of `quadraticAffine L u` is the affine map
`x ↦ (L + L.adjoint) x - u`. -/
theorem gradient_quadraticAffine
    (L : H →L[ℝ] H) (u : H) :
    ∇ (quadraticAffine L u) = fun x ↦ (L + L.adjoint) x - u := by
  exact gradient_eq (quadraticAffine_hasGradientAt L u)

-- Proof sketch: the gradient map is affine with constant linear part
-- `L + L.adjoint`, so its Fréchet derivative is that operator at every point.
/-- The gradient map of `quadraticAffine L u` has constant Fréchet derivative
`L + L.adjoint`. -/
theorem hasFDerivAt_gradient_quadraticAffine
    (L : H →L[ℝ] H) (u x : H) :
    HasFDerivAt (∇ (quadraticAffine L u))
      (L + L.adjoint) x := by
  -- Rewrite the gradient as an affine map and differentiate that explicit formula.
  rw [gradient_quadraticAffine L u]
  exact (L + L.adjoint).hasFDerivAt.sub_const u

-- Proof sketch: take `fderiv` in the preceding `HasFDerivAt` statement.
/-- The Fréchet derivative of the gradient of `quadraticAffine L u` is
`L + L.adjoint`. -/
theorem fderiv_gradient_quadraticAffine
    (L : H →L[ℝ] H) (u x : H) :
    fderiv ℝ (∇ (quadraticAffine L u)) x =
      (L + L.adjoint) := by
  -- The derivative is the linear part identified in the previous theorem.
  exact (hasFDerivAt_gradient_quadraticAffine L u x).fderiv

end

end ContinuousLinearMap
