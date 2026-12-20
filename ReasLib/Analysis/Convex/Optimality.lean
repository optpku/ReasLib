/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Constrained and unconstrained optimality for differentiable convex functions -/
public section
open Set

/-- A differentiable point of a convex function is an unconstrained minimum
exactly when its canonical derivative vanishes. Differentiability is pointwise;
no continuity of the derivative is required. -/
theorem ConvexOn.isMinOn_univ_iff_fderiv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hc : ConvexOn ℝ univ f) (hd : DifferentiableAt ℝ f x) :
    IsMinOn f univ x ↔ fderiv ℝ f x = 0 := by
  constructor
  · intro hmin
    exact (hmin.isLocalMin (by simp)).fderiv_eq_zero
  · intro hzero y _
    have h := hc.firstOrder_of_hasFDerivAt hd.hasFDerivAt (mem_univ x) (mem_univ y)
    simpa [hzero] using h

/-- A point with zero Fréchet derivative is a global minimizer of a real-valued convex
function on a real normed space. The first-order support inequality along each affine
line through the point reduces to the comparison of function values. -/
theorem ConvexOn.isMinOn_univ_of_hasFDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hc : ConvexOn ℝ univ f)
    (hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) x) : IsMinOn f univ x := by
  rw [isMinOn_univ_iff]
  intro y
  simpa using hc.firstOrder_of_hasFDerivAt hd (mem_univ x) (mem_univ y)

open scoped Gradient

/-- A real-valued convex function on a complete real inner product space attains a global
minimum at any point where it is differentiable and its gradient vanishes. -/
theorem ConvexOn.isMinOn_univ_of_gradient_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xStar : E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : DifferentiableAt ℝ f xStar) (hgrad : ∇ f xStar = 0) :
    IsMinOn f Set.univ xStar := by
  apply (hf_conv.isMinOn_univ_iff_fderiv_eq_zero hf_diff).mpr
  rw [← toDual_gradient, hgrad, map_zero]

/-- For a real-valued convex function on an entire complete real inner product space,
a point of differentiability is a global minimizer exactly when its gradient vanishes. -/
theorem ConvexOn.isMinOn_univ_iff_gradient_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : E} (hc : ConvexOn ℝ univ f) (hd : DifferentiableAt ℝ f x) :
    IsMinOn f univ x ↔ ∇ f x = 0 := by
  rw [hc.isMinOn_univ_iff_fderiv_eq_zero hd]
  constructor
  · intro hzero
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, map_zero]
    exact hzero
  · intro hzero
    rw [← toDual_gradient, hzero, map_zero]

/-- A feasible point minimizes a real-valued convex function on `Q` exactly when its
within-set derivative `D` is nonnegative on every feasible displacement. -/
theorem ConvexOn.isMinOn_iff_forall_hasFDerivWithinAt_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {xStar : E} {D : E →L[ℝ] ℝ}
    (hf_conv : ConvexOn ℝ Q f) (hxStar : xStar ∈ Q)
    (hf_deriv : HasFDerivWithinAt f D Q xStar) :
    IsMinOn f Q xStar ↔ ∀ x ∈ Q, 0 ≤ D (x - xStar) := by
  constructor
  · intro hmin x hx
    have hdir : x - xStar ∈ posTangentConeAt Q xStar :=
      sub_mem_posTangentConeAt_of_segment_subset (hf_conv.1.segment_subset hxStar hx)
    exact hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hf_deriv hdir
  · intro hvari
    rw [isMinOn_iff]
    intro x hx
    exact (le_add_of_nonneg_right (hvari x hx)).trans
      (hf_conv.firstOrder_of_hasFDerivWithinAt hf_deriv hxStar hx)

/-- A feasible point minimizes a convex function on `Q` exactly when every feasible displacement
has nonnegative pairing with an ambient gradient witness at that point. -/
theorem ConvexOn.isMinOn_iff_variational_inequality_of_hasGradientAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ} {xStar g : E}
    (hf_conv : ConvexOn ℝ Q f) (hxStar : xStar ∈ Q) (hf_grad : HasGradientAt f g xStar) :
    IsMinOn f Q xStar ↔ ∀ x ∈ Q, 0 ≤ inner ℝ g (x - xStar) := by
  simpa only [InnerProductSpace.toDual_apply_apply] using
    hf_conv.isMinOn_iff_forall_hasFDerivWithinAt_nonneg hxStar
      hf_grad.hasFDerivAt.hasFDerivWithinAt

/-- For a convex function `f` on `Q` that is differentiable at the feasible point `xStar`,
constrained optimality at `xStar` is equivalent to the variational inequality
`⟪∇ f xStar, x - xStar⟫ ≥ 0` for every `x ∈ Q`. -/
theorem ConvexOn.isMinOn_iff_gradient_variational_inequality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ} {xStar : E}
    (hf_conv : ConvexOn ℝ Q f) (hxStar : xStar ∈ Q) (hf_diff : DifferentiableAt ℝ f xStar) :
    IsMinOn f Q xStar ↔ ∀ x ∈ Q, 0 ≤ inner ℝ (∇ f xStar) (x - xStar) :=
  hf_conv.isMinOn_iff_variational_inequality_of_hasGradientAt hxStar hf_diff.hasGradientAt
