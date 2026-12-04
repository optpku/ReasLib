/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/README.md (formalization contributor).
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Real
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-!
# The gradient of a conjugate as an inverse gradient

For a differentiable potential on a real Hilbert space whose gradient is bijective
and differs from the identity by a Lipschitz map with constant less than one, the
inverse gradient gives the unique maximizer in the real conjugate formula. If the
inverse gradient is differentiable, it is also the gradient of the conjugate.
-/

public section

open scoped Gradient InnerProductSpace NNReal

open InnerProductSpace

namespace ConvexAnalysis

/-- A map uniformly closer than one to the identity is strictly monotone in the real
inner product. -/
private lemma inner_sub_pos_of_approximates_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → E) (c : ℝ≥0)
    (h_approx : ApproximatesLinearOn f (1 : E →L[ℝ] E) Set.univ c)
    (hc : (c : ℝ) < 1) {u v : E} (huv : u ≠ v) :
    0 < ⟪f u - f v, u - v⟫_ℝ := by
  -- Separate the identity contribution from the contraction error.
  have h_error := h_approx u (Set.mem_univ u) v (Set.mem_univ v)
  simp only [one_apply_eq_self] at h_error
  have h_inner_error := abs_real_inner_le_norm (f u - f v - (u - v)) (u - v)
  have h_error_inner_lower :
      -(c : ℝ) * ‖u - v‖ ^ 2 ≤ ⟪f u - f v - (u - v), u - v⟫_ℝ := by
    have h_abs :
        |⟪f u - f v - (u - v), u - v⟫_ℝ| ≤ (c : ℝ) * ‖u - v‖ ^ 2 := by
      calc
        |⟪f u - f v - (u - v), u - v⟫_ℝ| ≤
            ‖f u - f v - (u - v)‖ * ‖u - v‖ := h_inner_error
        _ ≤ ((c : ℝ) * ‖u - v‖) * ‖u - v‖ := by
          gcongr
        _ = (c : ℝ) * ‖u - v‖ ^ 2 := by ring
    simpa only [neg_mul] using neg_le_of_abs_le h_abs
  have h_norm_sq_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
  have h_main : 0 < (1 - (c : ℝ)) * ‖u - v‖ ^ 2 :=
    mul_pos (sub_pos.mpr hc) h_norm_sq_pos
  -- Recombine the error and identity terms into the desired pairing.
  rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq] at h_error_inner_lower
  rw [inner_sub_left]
  nlinarith

/-- The derivative of a smooth function along an affine line is its gradient paired with
the line direction. -/
private lemma hasDerivAt_along_affine_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E → ℝ} (hH : Differentiable ℝ H) (z d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ H (z + s • d))
      ⟪gradient H (z + t • d), d⟫_ℝ t := by
  -- Differentiate the affine parametrization and then compose with `H`.
  have h_line_raw := (hasDerivAt_const t z).add ((hasDerivAt_id t).smul_const d)
  have h_line_fun :
      (fun s : ℝ ↦ z) + (fun s : ℝ ↦ id s • d) = fun s : ℝ ↦ z + s • d := by
    funext s
    rfl
  have h_line : HasDerivAt (fun s : ℝ ↦ z + s • d) d t := by
    rw [← h_line_fun]
    simpa only [zero_add, one_smul] using h_line_raw
  have h_comp := hH.differentiableAt.hasGradientAt.hasFDerivAt.comp_hasDerivAt t h_line
  have h_comp_fun :
      H ∘ (fun s : ℝ ↦ z + s • d) = fun s : ℝ ↦ H (z + s • d) := rfl
  rw [← h_comp_fun]
  simpa only [toDual_apply_apply] using h_comp

/-- Along every nonconstant affine line, a differentiable potential whose gradient approximates
the identity is strictly convex. -/
private lemma strictConvexOn_affine_line_of_gradient_approximates_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : E → ℝ) (c : ℝ≥0) (h_H_diff : Differentiable ℝ H)
    (h_approx : ApproximatesLinearOn (gradient H) (1 : E →L[ℝ] E) Set.univ c)
    (hc : (c : ℝ) < 1) (z d : E) (hd : d ≠ 0) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ H (z + t • d)) := by
  have h_line_deriv (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ H (z + s • d))
        ⟪gradient H (z + t • d), d⟫_ℝ t :=
    hasDerivAt_along_affine_line h_H_diff z d t
  have h_deriv_strict : StrictMono (deriv fun t : ℝ ↦ H (z + t • d)) := by
    intro a b hab
    rw [(h_line_deriv a).deriv, (h_line_deriv b).deriv]
    have h_scale : z + b • d - (z + a • d) = (b - a) • d := by
      module
    have h_points_ne : z + b • d ≠ z + a • d := by
      intro h_points
      have h_smul : (b - a) • d = 0 := by
        rw [← h_scale]
        exact sub_eq_zero.mpr h_points
      exact hd (smul_eq_zero.mp h_smul |>.resolve_left (sub_ne_zero.mpr hab.ne'))
    have h_positive := inner_sub_pos_of_approximates_identity
      (gradient H) c h_approx hc h_points_ne
    rw [h_scale, inner_smul_right, inner_sub_left] at h_positive
    nlinarith
  -- The one-dimensional derivative criterion now gives strict convexity.
  exact h_deriv_strict.strictConvexOn_univ_of_deriv
    (h_H_diff.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))

/-- The inverse-gradient point uniquely maximizes the pairing minus a differentiable potential
whose gradient is a contraction perturbation of the identity. -/
theorem isGreatest_pairing_sub_at_inv_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : E → ℝ) (c : ℝ≥0) (h_H_diff : Differentiable ℝ H)
    (h_approx : ApproximatesLinearOn (gradient H) (1 : E →L[ℝ] E) Set.univ c)
    (hc : (c : ℝ) < 1) (h_bij : Function.Bijective (gradient H)) (x : E) :
    IsGreatest (Set.range (fun y ↦ ⟪x, y⟫_ℝ - H y))
        (⟪x, Function.invFun (gradient H) x⟫_ℝ - H (Function.invFun (gradient H) x)) ∧
      ∀ y, ⟪x, y⟫_ℝ - H y =
          ⟪x, Function.invFun (gradient H) x⟫_ℝ - H (Function.invFun (gradient H) x) →
        y = Function.invFun (gradient H) x := by
  let z := Function.invFun (gradient H) x
  have h_gradient_z : gradient H z = x := Function.rightInverse_invFun h_bij.2 x
  -- Strict convexity on the line from `z` to any other point gives the supporting inequality.
  have h_strict_support {y : E} (hy : y ≠ z) :
      ⟪x, y⟫_ℝ - H y < ⟪x, z⟫_ℝ - H z := by
    have hd : y - z ≠ 0 := sub_ne_zero.mpr hy
    have h_line_convex := strictConvexOn_affine_line_of_gradient_approximates_identity
      H c h_H_diff h_approx hc z (y - z) hd
    have h_line_deriv := hasDerivAt_along_affine_line h_H_diff z (y - z) 0
    have h_slope := h_line_convex.lt_slope_of_hasDerivAt
      (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one h_line_deriv
    have h_endpoint : z + (1 : ℝ) • (y - z) = y := by
      module
    have h_tangent : ⟪x, y - z⟫_ℝ < H y - H z := by
      rw [slope_def_field] at h_slope
      rw [h_endpoint, zero_smul, add_zero, h_gradient_z] at h_slope
      simpa only [sub_zero, div_one] using h_slope
    rw [inner_sub_right] at h_tangent
    linarith
  have h_maximal (y : E) : ⟪x, y⟫_ℝ - H y ≤ ⟪x, z⟫_ℝ - H z := by
    by_cases hy : y = z
    · rw [hy]
    · exact (h_strict_support hy).le
  constructor
  · constructor
    · exact ⟨z, rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact h_maximal y
  · intro y hy
    by_contra hyz
    exact (h_strict_support hyz).ne hy

/-- For a differentiable potential with bijective gradient that is a contraction
perturbation of the identity, the conjugate equals the pairing minus the potential
at the inverse-gradient point. -/
theorem conjugate_eq_inner_inv_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : E → ℝ) (c : ℝ≥0) (hH : Differentiable ℝ H)
    (hApprox : ApproximatesLinearOn (gradient H) (1 : E →L[ℝ] E) Set.univ c)
    (hc : (c : ℝ) < 1) (hBij : Function.Bijective (gradient H)) (x : E) :
    conjugate H x =
      ⟪x, Function.invFun (gradient H) x⟫_ℝ - H (Function.invFun (gradient H) x) := by
  rw [conjugate_apply]
  exact (isGreatest_pairing_sub_at_inv_gradient H c hH hApprox hc hBij x).1.csSup_eq

/-- The conjugate gradient is the inverse of the original gradient when the potential
is differentiable, its bijective gradient is a contraction perturbation of the identity,
and the inverse gradient is differentiable. -/
theorem hasGradientAt_conjugate_of_approximates_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : E → ℝ) (c : ℝ≥0) (hH : Differentiable ℝ H)
    (hApprox : ApproximatesLinearOn (gradient H) (1 : E →L[ℝ] E) Set.univ c)
    (hc : (c : ℝ) < 1) (hBij : Function.Bijective (gradient H))
    (hInv : Differentiable ℝ (Function.invFun (gradient H))) (x : E) :
    HasGradientAt (conjugate H) (Function.invFun (gradient H) x) x := by
  let g := Function.invFun (gradient H)
  have h_g_deriv : HasFDerivAt g (fderiv ℝ g x) x :=
    hInv.differentiableAt.hasFDerivAt
  have h_H_deriv :
      HasFDerivAt H (toDual ℝ _ (gradient H (g x))) (g x) :=
    hH.differentiableAt.hasGradientAt.hasFDerivAt
  have h_gradient_g : gradient H (g x) = x := Function.rightInverse_invFun hBij.2 x
  have h_pairing_deriv := (hasFDerivAt_id x).inner ℝ h_g_deriv
  have h_composed_deriv := h_H_deriv.comp x h_g_deriv
  have h_difference_deriv := h_pairing_deriv.sub h_composed_deriv
  have h_derivative_eq :
      (fderivInnerCLM ℝ (x, g x)).comp
          ((1 : E →L[ℝ] E).prod
            (fderiv ℝ g x)) -
        (toDual ℝ _ (gradient H (g x))).comp (fderiv ℝ g x) =
          toDual ℝ _ (g x) := by
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, one_apply_eq_self,
      toDual_apply_apply, h_gradient_g]
    rw [real_inner_comm v (g x)]
    ring
  have h_expression_gradient :
      HasGradientAt (fun y ↦ ⟪y, g y⟫_ℝ - H (g y)) (g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact h_difference_deriv.congr_fderiv h_derivative_eq
  have h_formula : ConvexAnalysis.conjugate H = fun y ↦ ⟪y, g y⟫_ℝ - H (g y) := by
    funext y
    exact conjugate_eq_inner_inv_gradient H c hH hApprox hc hBij y
  -- Transfer the derivative computation through the maximizer formula.
  rw [h_formula]
  exact h_expression_gradient

end ConvexAnalysis
