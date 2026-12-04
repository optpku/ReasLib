/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.InnerProductSpace.StrongDual
import ReasLib.Analysis.Normed.Normalize

/-!
# Line derivatives and steepest descent

At a point of Fréchet differentiability in a real Hilbert space, a line
derivative is the inner product of the gradient with the line direction.
For an affine line from `x` to `y`, the direction is `y - x` and the
gradient is evaluated at the given line parameter. Among unit directions
the line derivative is bounded below by the negative gradient norm. A
nonzero gradient attains this bound in its negative normalized direction.
-/

public section

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A gradient witness identifies the line derivative of `J` at `f` in direction `h`
with `inner ℝ g h`. -/
theorem HasGradientAt.hasLineDerivAt {J : H → ℝ} {f g : H} (hJ : HasGradientAt J g f) (h : H) :
    HasLineDerivAt ℝ J (inner ℝ g h) f h := by
  simpa [InnerProductSpace.toDual_apply_apply] using hJ.hasFDerivAt.hasLineDerivAt h

/-- If `J : H → ℝ` is Fréchet differentiable at `f`, then for every
`h : H` the map `τ ↦ J (f + τ • h)` is differentiable at `0` with derivative
`inner ℝ (gradient J f) h`. -/
theorem DifferentiableAt.hasDerivAt_line_inner_gradient (J : H → ℝ) (f h : H)
    (hJ : DifferentiableAt ℝ J f) :
    HasDerivAt (fun τ : ℝ ↦ J (f + τ • h)) (inner ℝ (gradient J f) h) 0 := by
  simpa [HasLineDerivAt] using hJ.hasGradientAt.hasLineDerivAt h

/-- Under differentiability at `f`, the line derivative of `J` in direction `h` is
`inner ℝ (gradient J f) h`. -/
theorem DifferentiableAt.lineDeriv_eq_inner_gradient (J : H → ℝ) (f h : H)
    (hJ : DifferentiableAt ℝ J f) :
    lineDeriv ℝ J f h = inner ℝ (gradient J f) h := by
  simpa using (hJ.hasGradientAt.hasLineDerivAt h).lineDeriv

/-- If `J` is Fréchet differentiable at the point with parameter `t` on the affine line
from `x` to `y`, the derivative of its restriction there pairs the gradient with `y - x`. -/
lemma deriv_lineMap_eq_inner_gradient (J : H → ℝ) (x y : H) (t : ℝ)
    (hJ : DifferentiableAt ℝ J (AffineMap.lineMap x y t)) :
    deriv (fun s : ℝ ↦ J (AffineMap.lineMap x y s)) t =
      inner ℝ (gradient J (AffineMap.lineMap x y t)) (y - x) := by
  -- Differentiate the composition with the affine line map.
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ J (AffineMap.lineMap x y s))
        ((fderiv ℝ J (AffineMap.lineMap x y t)) (y - x)) t := by
    exact hJ.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  -- The Fréchet derivative of `J` is the inner product with the gradient.
  calc
    deriv (fun s : ℝ ↦ J (AffineMap.lineMap x y s)) t
        = (fderiv ℝ J (AffineMap.lineMap x y t)) (y - x) := hcomp.deriv
    _ = inner ℝ (gradient J (AffineMap.lineMap x y t)) (y - x) := by
      rw [← inner_gradient_left (f := J) (x := AffineMap.lineMap x y t) (y := y - x)]

/-- If `J` is C² at the point with parameter `t` on the affine line from `x` to `y`,
the derivative of its restriction there is the inner product of the gradient with `y - x`. -/
lemma hasDerivAt_lineMap_eq_inner_gradient (J : H → ℝ) {x y : H} {t : ℝ}
    (hJt : ContDiffAt ℝ 2 J (AffineMap.lineMap x y t)) :
    HasDerivAt (fun r : ℝ ↦ J (AffineMap.lineMap x y r))
      (inner ℝ (gradient J (AffineMap.lineMap x y t)) (y - x)) t := by
  rw [inner_gradient_left]
  exact (hJt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    AffineMap.hasDerivAt_lineMap

open scoped Gradient

/-- The negative of the normalized gradient lies on the unit sphere when the gradient is
nonzero. -/
private lemma neg_normalize_gradient_mem_unitSphere
    {f : H → ℝ} {xBar : H} (hgrad : ∇ f xBar ≠ 0) :
    -NormedSpace.normalize (∇ f xBar) ∈ Metric.sphere (0 : H) 1 := by
  rw [← NormedSpace.normalize_neg]
  exact NormedSpace.normalize_mem_unitSphere (neg_ne_zero.mpr hgrad)

/-- At a point of Fréchet differentiability, the line derivative in every unit direction
is bounded below by the negative of the gradient norm. -/
theorem neg_norm_gradient_le_lineDeriv_of_mem_unitSphere
    {f : H → ℝ} {xBar s : H} (hf : DifferentiableAt ℝ f xBar)
    (hs : s ∈ Metric.sphere (0 : H) 1) :
    -‖∇ f xBar‖ ≤ lineDeriv ℝ f xBar s := by
  rw [DifferentiableAt.lineDeriv_eq_inner_gradient f xBar s hf]
  rw [mem_sphere_zero_iff_norm] at hs
  have hbound : -(‖∇ f xBar‖ * ‖s‖) ≤ inner ℝ (∇ f xBar) s :=
    neg_le_of_abs_le (abs_real_inner_le_norm (∇ f xBar) s)
  simpa [hs] using hbound

/-- At a point with nonzero gradient, the line derivative in the negative normalized
gradient direction equals the negative of the gradient norm. -/
theorem lineDeriv_neg_normalize_gradient
    {f : H → ℝ} {xBar : H} (hgrad : ∇ f xBar ≠ 0) :
    lineDeriv ℝ f xBar (-NormedSpace.normalize (∇ f xBar)) = -‖∇ f xBar‖ := by
  have hf : DifferentiableAt ℝ f xBar := by
    by_contra hnot_diff
    exact hgrad (gradient_eq_zero_of_not_differentiableAt hnot_diff)
  have hnormalized :
      inner ℝ (∇ f xBar) (NormedSpace.normalize (∇ f xBar)) = ‖∇ f xBar‖ := by
    simpa only [NormedSpace.normalize] using
      (ReasLib.Analysis.InnerProductSpace.inner_gradient_normalized_eq_norm (f := f) (x := xBar))
  rw [DifferentiableAt.lineDeriv_eq_inner_gradient f xBar _ hf, inner_neg_right, hnormalized]

/-- At a point with nonzero gradient, the negative normalized gradient lies on the unit
sphere and minimizes the line derivative over all unit directions. -/
theorem isMinOn_lineDeriv_unitSphere_neg_normalize_gradient
    {f : H → ℝ} {xBar : H} (hgrad : ∇ f xBar ≠ 0) :
    -NormedSpace.normalize (∇ f xBar) ∈ Metric.sphere (0 : H) 1 ∧
      IsMinOn (lineDeriv ℝ f xBar) (Metric.sphere (0 : H) 1)
        (-NormedSpace.normalize (∇ f xBar)) := by
  have hf : DifferentiableAt ℝ f xBar := by
    by_contra hnot_diff
    exact hgrad (gradient_eq_zero_of_not_differentiableAt hnot_diff)
  refine ⟨neg_normalize_gradient_mem_unitSphere hgrad, isMinOn_iff.mpr ?_⟩
  intro s hs
  rw [lineDeriv_neg_normalize_gradient hgrad]
  exact neg_norm_gradient_le_lineDeriv_of_mem_unitSphere hf hs
