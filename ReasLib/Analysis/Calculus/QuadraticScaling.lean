/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Quadratic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Support

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Quadratic scaling of objectives

For a spatial scale `c`, the scaled objective takes the value
`c ^ 2 * F (c⁻¹ • z)` at `z`. Scaling preserves differentiability and
continuous differentiability. For nonzero `c` it preserves the strong
convexity modulus on the whole space. In a real Hilbert space, the gradient
acquires a factor of `c`, and the derivative of the gradient of a twice
continuously differentiable objective is evaluated at the inverse-dilated
point with no additional factor.

The standard quadratic has the same homogeneity. Subtracting it commutes
with this scaling, and the topological support of the resulting difference
is dilated by `c`.
-/

public section

universe u

open scoped Pointwise

namespace BFGS.Scale

/-- The objective obtained by dilating space by `c` and objective values by `c ^ 2`. -/
@[expose] noncomputable def objective {E : Type u} [SMul ℝ E] (c : ℝ) (F : E → ℝ) (z : E) : ℝ :=
  c ^ 2 * F (c⁻¹ • z)

/-- A quadratically scaled objective evaluates at the inverse-scaled argument. -/
theorem objective_apply {E : Type u} [SMul ℝ E] (c : ℝ) (F : E → ℝ) (z : E) :
    objective c F z = c ^ 2 * F (c⁻¹ • z) := by
  -- Unfolding exposes the inverse dilation followed by quadratic value scaling.
  rfl

/-- Scalar dilation of the argument and quadratic scaling of values preserve
differentiability. -/
theorem objective_differentiable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {F : E → ℝ} (hF : Differentiable ℝ F) :
    Differentiable ℝ (objective c F) := by
  -- Compose with the continuous scalar dilation and then scale the real output.
  unfold objective
  fun_prop

/-- Scalar dilation of the argument and quadratic scaling of values preserve
continuous differentiability. -/
theorem objective_contDiff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (c : ℝ) {F : E → ℝ} (hF : ContDiff ℝ m F) :
    ContDiff ℝ m (objective c F) := by
  -- Both scalar dilations are continuously differentiable at every order.
  unfold objective
  fun_prop

/-- Quadratic objective scaling by a nonzero scalar preserves strong convexity on the
whole space with the same modulus. -/
theorem strongConvexOn_objective {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c m : ℝ} (hc : c ≠ 0) {F : E → ℝ}
    (hF : StrongConvexOn Set.univ m F) :
    StrongConvexOn Set.univ m (objective c F) := by
  -- Apply the original strong-convexity inequality to the inverse-scaled endpoints.
  rw [StrongConvexOn, UniformConvexOn] at hF ⊢
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hbase := hF.2 (Set.mem_univ (c⁻¹ • x)) (Set.mem_univ (c⁻¹ • y)) ha hb hab
  have hscaled := mul_le_mul_of_nonneg_left hbase (sq_nonneg c)
  have hnorm : c ^ 2 * ‖c⁻¹ • x - c⁻¹ • y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, pow_two, pow_two]
    field_simp [abs_ne_zero.mpr hc]
    rw [sq_abs]
  -- The spatial and value scalings cancel in the quadratic modulus term.
  calc
    objective c F (a • x + b • y) =
        c ^ 2 * F (a • (c⁻¹ • x) + b • (c⁻¹ • y)) := by
      rw [objective_apply, smul_add, smul_smul, smul_smul]
      congr 2
      module
    _ ≤ c ^ 2 * (a • F (c⁻¹ • x) + b • F (c⁻¹ • y) -
        a * b * (m / 2 * ‖c⁻¹ • x - c⁻¹ • y‖ ^ 2)) := hscaled
    _ = a • objective c F x + b • objective c F y -
        a * b * (m / 2 * ‖x - y‖ ^ 2) := by
      simp only [objective_apply, smul_eq_mul]
      calc
        c ^ 2 * (a * F (c⁻¹ • x) + b * F (c⁻¹ • y) -
            a * b * (m / 2 * ‖c⁻¹ • x - c⁻¹ • y‖ ^ 2)) =
            a * (c ^ 2 * F (c⁻¹ • x)) + b * (c ^ 2 * F (c⁻¹ • y)) -
              a * b * (m / 2 * (c ^ 2 *
                ‖c⁻¹ • x - c⁻¹ • y‖ ^ 2)) := by ring
        _ = a * (c ^ 2 * F (c⁻¹ • x)) + b * (c ^ 2 * F (c⁻¹ • y)) -
              a * b * (m / 2 * ‖x - y‖ ^ 2) := by rw [hnorm]

/-- On a complete real inner-product space, quadratic objective scaling multiplies
the gradient by the spatial scale. -/
theorem gradient_objective_of_completeSpace {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : c ≠ 0)
    {F : E → ℝ} (hF : Differentiable ℝ F) (z : E) :
    gradient (objective c F) z = c • gradient F (c⁻¹ • z) := by
  -- First normalize the derivative before transporting it through the Riesz equivalence.
  have hobjective : objective c F = c ^ 2 • (fun w ↦ F (c⁻¹ • w)) := by
    rfl
  have hinner : DifferentiableAt ℝ (fun w ↦ F (c⁻¹ • w)) z := by
    fun_prop
  have hderiv : fderiv ℝ (objective c F) z =
      c • fderiv ℝ F (c⁻¹ • z) := by
    rw [hobjective, fderiv_const_smul hinner, fderiv_comp_smul, smul_smul]
    congr 1
    field_simp
  apply (InnerProductSpace.toDual ℝ E).injective
  simpa only [toDual_gradient, map_smul] using hderiv

/-- The gradient of a nontrivially scaled objective is the correspondingly scaled
gradient at the inverse-scaled point. -/
theorem gradient_objective {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Differentiable ℝ F)
    (z : EuclideanSpace ℝ (Fin n)) :
    gradient (objective c F) z = c • gradient F (c⁻¹ • z) := by
  -- Specialize the Hilbert-space scaling identity to the finite Euclidean space.
  exact gradient_objective_of_completeSpace hc hF z

/-- For a twice continuously differentiable objective on a real Hilbert space, the
derivative of its quadratically scaled gradient agrees with the original derivative at
the inverse-dilated point when the scale is nonzero. -/
theorem fderiv_gradient_objective {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : c ≠ 0)
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (z : E) :
    fderiv ℝ (gradient (objective c F)) z = fderiv ℝ (gradient F) (c⁻¹ • z) := by
  -- The preceding gradient formula gives a function equality suitable for differentiation.
  have hgradient : gradient (objective c F) =
      fun w ↦ c • gradient F (c⁻¹ • w) := by
    funext w
    have hTwoNeZero : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
    exact gradient_objective_of_completeSpace hc (hF.differentiable hTwoNeZero) w
  -- The two scalar factors cancel when differentiating the scaled gradient.
  rw [hgradient]
  have hscaled : (fun w ↦ c • gradient F (c⁻¹ • w)) =
      c • (fun w ↦ gradient F (c⁻¹ • w)) := by
    rfl
  rw [hscaled, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul,
    smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Subtracting the standard quadratic from a scaled objective commutes with
quadratic value scaling and inverse dilation. -/
theorem objective_sub_standardQuadratic_apply {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : c ≠ 0) (F : E → ℝ) (z : E) :
    (objective c F - (standardQuadratic : E → ℝ)) z =
      c ^ 2 * (F - (standardQuadratic : E → ℝ)) (c⁻¹ • z) := by
  -- Expand only the two computation interfaces, leaving a scalar norm identity.
  simp only [Pi.sub_apply, objective_apply, standardQuadratic_apply, norm_smul,
    Real.norm_eq_abs, norm_inv]
  -- The square removes the absolute value, and the nonzero scale clears its inverse.
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  field_simp [habs]
  rw [sq_abs]
  ring

/-- Scalar dilation carries the topological support of an objective's difference
from the standard quadratic onto the support of the scaled difference. -/
theorem tsupport_sub_quadratic {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : c ≠ 0) (F : E → ℝ) :
    _root_.tsupport (objective c F - standardQuadratic) =
      c • _root_.tsupport (F - standardQuadratic) := by
  -- Package the pointwise quadratic identity as output scaling after inverse dilation.
  have hscaled : objective c F - standardQuadratic =
      (fun r : ℝ ↦ c ^ 2 * r) ∘
        ((F - (standardQuadratic : E → ℝ)) ∘
          (Homeomorph.smulOfNeZero c hc).symm) := by
    funext z
    rw [Function.comp_apply, Function.comp_apply,
      Homeomorph.smulOfNeZero_symm_apply]
    exact objective_sub_standardQuadratic_apply hc F z
  calc
    _ = _root_.tsupport
        ((F - (standardQuadratic : E → ℝ)) ∘
          (Homeomorph.smulOfNeZero c hc).symm) := by
      rw [hscaled]
      apply tsupport_comp_eq
      intro r
      simp [hc]
    -- A homeomorphic inverse dilation pulls support back to scalar dilation of the set.
    _ = ((Homeomorph.smulOfNeZero c hc).symm) ⁻¹'
        _root_.tsupport (F - standardQuadratic) :=
      tsupport_comp_eq_preimage (F - standardQuadratic)
        (Homeomorph.smulOfNeZero c hc).symm
    _ = c • _root_.tsupport (F - standardQuadratic) := by
      simpa only [Homeomorph.smulOfNeZero_symm_apply] using
        Set.preimage_smul_inv₀ hc (_root_.tsupport (F - standardQuadratic))

end BFGS.Scale
