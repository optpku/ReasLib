/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.HessianLowerBound
public import ReasLib.Analysis.Convex.Hessian
public import Mathlib.Analysis.Calculus.MeanValue
import ReasLib.Analysis.Calculus.Gradient.Hessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gradient secant bounds from Hessian bounds

Quadratic-form bounds on the Hessian control the inner product of a gradient
difference with the corresponding displacement. A positive uniform lower bound
gives strong monotonicity and strictly positive pairings at distinct points.
A uniform operator-norm bound makes the gradient Lipschitz and bounds the
absolute pairing by the bound times the squared displacement norm.
-/

public section

universe u

/-- A positive global Hessian lower bound makes the gradient strongly monotone along
every displacement. -/
theorem inner_gradient_sub_ge_of_hessian_lower_bound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (m : ℝ) (hf : ContDiff ℝ 2 f) (hm : 0 < m)
    (h_lower : ∀ x v : E,
      m * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v)
    (x y : E) :
    m * ‖y - x‖ ^ 2 ≤ inner ℝ (gradient f y - gradient f x) (y - x) := by
  have hxy := hf.first_order_of_hessian_lower_bound f m h_lower x y
  have hyx := hf.first_order_of_hessian_lower_bound f m h_lower y x
  have hdisplacement : x - y = -(y - x) := by
    abel
  rw [hdisplacement, inner_neg_right, norm_neg] at hyx
  rw [inner_sub_left]
  nlinarith

/-- A positive Hessian lower bound gives strict gradient-secant curvature for distinct
points. -/
theorem inner_gradient_sub_pos_of_hessian_lower_bound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (m : ℝ) (hf : ContDiff ℝ 2 f) (hm : 0 < m)
    (h_lower : ∀ x v : E,
      m * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v)
    {x y : E} (hxy : x ≠ y) :
    0 < inner ℝ (gradient f y - gradient f x) (y - x) := by
  have hnorm : 0 < ‖y - x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hquadratic : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos hnorm
  have hleft : 0 < m * ‖y - x‖ ^ 2 := mul_pos hm hquadratic
  exact lt_of_lt_of_le hleft
    (inner_gradient_sub_ge_of_hessian_lower_bound f m hf hm h_lower x y)

/-- For a globally twice continuously differentiable function whose Hessian quadratic form
is bounded above by `M * ‖v‖²` in every direction `v`, the gradient difference paired with
the displacement from `x` to `y` is at most `M * ‖y - x‖²`. -/
theorem inner_gradient_sub_le_of_hessian_upper_bound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (M : ℝ) (hf : ContDiff ℝ 2 f)
    (hUpper : ∀ z v : E, iteratedFDeriv ℝ 2 f z ![v, v] ≤ M * ‖v‖ ^ 2)
    (x y : E) :
    inner ℝ (gradient f y - gradient f x) (y - x) ≤ M * ‖y - x‖ ^ 2 := by
  let g (t : ℝ) := inner ℝ (gradient f (AffineMap.lineMap x y t)) (y - x)
  have hDeriv (t : ℝ) :
      HasDerivAt g (inner ℝ (hessian f (AffineMap.lineMap x y t) (y - x)) (y - x)) t :=
    hasDerivAt_inner_gradient_lineMap f hf.contDiffAt
  have hBound (t : ℝ) : deriv g t ≤ M * ‖y - x‖ ^ 2 := by
    rw [(hDeriv t).deriv, hessian_apply_inner]
    exact hUpper (AffineMap.lineMap x y t) (y - x)
  have hSecant := image_sub_le_mul_sub_of_deriv_le
    (fun t ↦ (hDeriv t).differentiableAt) hBound (x := 0) (y := 1) zero_le_one
  simpa only [g, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, inner_sub_left,
    sub_zero, mul_one] using hSecant

/-- A uniform operator-norm bound on the derivative of a gradient controls gradient
differences along every chord. -/
theorem norm_gradient_sub_le_of_hessian_norm_le
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {M : ℝ} (hgradient : Differentiable ℝ (gradient f))
    (hbound : ∀ z : E, ‖fderiv ℝ (gradient f) z‖ ≤ M) (x y : E) :
    ‖gradient f y - gradient f x‖ ≤ M * ‖y - x‖ := by
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Set.univ) (f := gradient f) (C := M) (x := x) (y := y)
    (fun z _ ↦ hgradient z) (fun z _ ↦ hbound z) convex_univ
    (Set.mem_univ x) (Set.mem_univ y)

/-- A uniform Hessian operator-norm bound controls the absolute value of the inner product
of the gradient secant with the displacement. -/
theorem abs_inner_gradient_sub_le_of_hessian_norm_le
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {M : ℝ} (hgradient : Differentiable ℝ (gradient f))
    (hbound : ∀ z : E, ‖fderiv ℝ (gradient f) z‖ ≤ M) (x y : E) :
    |inner ℝ (gradient f y - gradient f x) (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
  have hsecant := norm_gradient_sub_le_of_hessian_norm_le hgradient hbound x y
  calc
    |inner ℝ (gradient f y - gradient f x) (y - x)| ≤
        ‖gradient f y - gradient f x‖ * ‖y - x‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (M * ‖y - x‖) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right hsecant (norm_nonneg (y - x))
    _ = M * ‖y - x‖ ^ 2 := by
      rw [pow_two, mul_assoc]

/-- The secant quadratic form lies between the signed bounds supplied by a uniform
Hessian operator-norm estimate. -/
theorem inner_gradient_sub_bounds_of_hessian_norm_le
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {M : ℝ} (hgradient : Differentiable ℝ (gradient f))
    (hbound : ∀ z : E, ‖fderiv ℝ (gradient f) z‖ ≤ M) (x y : E) :
    -M * ‖y - x‖ ^ 2 ≤ inner ℝ (gradient f y - gradient f x) (y - x) ∧
      inner ℝ (gradient f y - gradient f x) (y - x) ≤ M * ‖y - x‖ ^ 2 := by
  have habs := abs_inner_gradient_sub_le_of_hessian_norm_le hgradient hbound x y
  simpa only [neg_mul] using (abs_le.mp habs)

/-- For a globally twice continuously differentiable function with a uniform Hessian
operator-norm bound, the gradient secant norm is bounded by that bound times the
distance between the endpoints. -/
theorem ContDiff.norm_gradient_sub_le_of_hessian_norm_le
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z : E, ‖fderiv ℝ (gradient f) z‖ ≤ M) (x y : E) :
    ‖gradient f y - gradient f x‖ ≤ M * ‖y - x‖ := by
  exact _root_.norm_gradient_sub_le_of_hessian_norm_le
    (hf.gradient_succ (n := 1)).differentiable_one hbound x y
