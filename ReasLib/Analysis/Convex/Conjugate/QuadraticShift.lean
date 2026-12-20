/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Attained
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Quadratic shifts of attained Fenchel conjugates

Adding `μ / 2 * ‖x‖²` to the attained conjugate of a quadratic core gives
a continuously differentiable function with a supporting paraboloid of
modulus `μ` at each point. Its gradient is the conjugate gradient plus
`μ • x`. If `μ ≥ 0` and the core has modulus `m`, the derivative has
global Lipschitz bound `m⁻¹ + μ`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace SmoothInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

namespace QuadraticCore

variable {H : E → ℝ} {m : ℝ} (hH : QuadraticCore H m)

/-- Add the quadratic `μ / 2 * ‖x‖ ^ 2` to the attained conjugate to obtain
strong convexity of modulus `μ` while retaining continuous differentiability. -/
noncomputable def shift (μ : ℝ) (x : E) : ℝ := hH.conjugate x + μ / 2 * ‖x‖ ^ 2

/-- For any real `μ`, the shifted conjugate is strongly convex with modulus `μ`
on the whole space. -/
theorem shift_stronglyConvex (μ : ℝ) : StrongConvexOn univ μ (hH.shift μ) := by
  rw [strongConvexOn_iff_convex]
  simpa only [shift, add_sub_cancel_right] using hH.convexOn_conjugate

/-- The shifted conjugate is continuously differentiable for every real shift. -/
theorem shift_contDiff (μ : ℝ) : ContDiff ℝ 1 (hH.shift μ) :=
  hH.contDiff_conjugate.add (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- At `x`, the Fréchet derivative of the shifted conjugate is the inner-product
functional represented by the conjugate gradient plus `μ • x`. -/
theorem hasFDerivAt_shift (μ : ℝ) (x : E) :
    HasFDerivAt (hH.shift μ) (innerSL ℝ (hH.gradient x + μ • x)) x := by
  have hlin : innerSL ℝ (hH.gradient x + μ • x) =
      innerSL ℝ (hH.gradient x) + (μ/2) • (2 • innerSL ℝ x) := by
    ext t
    simp only [add_apply, smul_apply,
      innerSL_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
    ring
  rw [hlin]
  exact (hH.hasFDerivAt_conjugate x).add
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (μ/2))

/-- For a nonnegative shift `μ`, the Fréchet derivative of the shifted conjugate is
globally Lipschitz with constant `m⁻¹ + μ`. -/
theorem shift_fderiv_lipschitz (μ : ℝ) (hμ : 0 ≤ μ) :
    LipschitzWith (hH.constant + ⟨μ, hμ⟩) (fderiv ℝ (hH.shift μ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [(hH.hasFDerivAt_shift μ x).fderiv, (hH.hasFDerivAt_shift μ y).fderiv,
    dist_eq_norm, ← map_sub, innerSL_apply_norm, dist_eq_norm]
  change ‖(hH.gradient x + μ • x) - (hH.gradient y + μ • y)‖ ≤
    (m⁻¹ + μ) * ‖x-y‖
  rw [show (hH.gradient x + μ • x) - (hH.gradient y + μ • y) =
    (hH.gradient x-hH.gradient y) + μ • (x-y) by module]
  calc
    _ ≤ ‖hH.gradient x-hH.gradient y‖ + ‖μ • (x-y)‖ := norm_add_le _ _
    _ ≤ m⁻¹ * ‖x-y‖ + μ * ‖x-y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hμ]
      exact add_le_add_left (hH.gradient_norm_sub x y) _
    _ = _ := by ring

/-- The shifted conjugate vanishes at the origin for every real shift. -/
theorem shift_zero (μ : ℝ) : hH.shift μ 0 = 0 := by
  simp only [shift, hH.conjugate_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]

/-- The shifted conjugate is bounded below everywhere by its added quadratic. -/
theorem shift_lower (μ : ℝ) (x : E) : μ / 2 * ‖x‖ ^ 2 ≤ hH.shift μ x := by
  have := hH.conjugate_nonneg x
  dsimp [shift]
  linarith

/-- For any real `μ`, the shifted conjugate has a global supporting paraboloid
at each point, given by the first-order expansion plus a quadratic term of modulus `μ`. -/
theorem shift_support (μ : ℝ) (x y : E) :
    hH.shift μ x + ⟪hH.gradient x + μ • x, y-x⟫ + μ/2 * ‖y-x‖^2 ≤ hH.shift μ y := by
  simpa only [innerSL_apply_apply] using
    (hH.shift_stronglyConvex μ).firstOrder_of_hasFDerivAt
      (hH.hasFDerivAt_shift μ x) (mem_univ x) (mem_univ y)

end QuadraticCore

end SmoothInterpolation
