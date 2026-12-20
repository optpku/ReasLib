/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.AffineModel
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Analysis.Convex.QuadraticRegularization
import ReasLib.Analysis.Calculus.FDeriv.Estimates

/-! # Affine and quadratic gradient models -/

@[expose] public section

open scoped Gradient InnerProductSpace
open InnerProductSpace

universe u

namespace ReasLib.Analysis.Convex

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The affine first-order model at `x` adds the pairing of the totalized gradient of `f`
at `x` with the displacement to the value `f x`. -/
def gradientAffineModel (f : H → ℝ) (x : H) : H → ℝ :=
  affineModelAt f (∇ f) x

/-- Evaluating the first-order Taylor model at `y` adds the inner product of `∇ f x`
with `y - x` to `f x`. -/
@[simp] theorem _root_.firstOrderTaylorModelAt_apply (f : H → ℝ) (x y : H) :
    gradientAffineModel f x y = f x + inner ℝ (∇ f x) (y - x) :=
  rfl

/-- For a C¹ function `f` with globally `L`-Lipschitz gradient, the absolute error of the
first-order Taylor model at `x` evaluated at `y` is at most `(L / 2) * ‖y - x‖ ^ 2`. -/
theorem abs_sub_gradientAffineModel_le
    {L : NNReal} {f : H → ℝ} (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f)) (x y : H) :
    |f y - gradientAffineModel f x y| ≤ ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  have hsmooth : is_l_smooth_on f Set.univ L :=
    is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
      ⟨fun z _ ↦ hf.differentiable_one z, hgrad.lipschitzOnWith⟩
  have hbound := norm_sub_sub_fderiv_le_of_lipschitzOnWith f L Set.univ x y
    hsmooth.1 hsmooth.2 (Set.subset_univ _)
  rw [firstOrderTaylorModelAt_apply, inner_gradient_left, ← sub_sub, ← Real.norm_eq_abs]
  exact hbound

/-- For a C¹ function `f` with globally `L`-Lipschitz gradient, the first-order Taylor model
at `x` plus `(L / 2) * ‖y - x‖ ^ 2` gives an upper bound for `f y`. -/
theorem _root_.taylor_upper_bound_of_contDiffOne_withLipschitzGradient
    {L : NNReal} {f : H → ℝ} (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f)) (x y : H) :
    f y ≤ gradientAffineModel f x y + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  have h := (abs_le.mp (abs_sub_gradientAffineModel_le hf hgrad x y)).2
  linarith

/-- For a C¹ function `f` with globally `L`-Lipschitz gradient, the affine first-order model
at `xBar` with a centered quadratic penalty of curvature `1 / h` bounds `f` from above at
every `x` if `h > 0` and `(L : ℝ) * h ≤ 1`. -/
theorem le_regularized_gradientAffineModel {L : NNReal}
    (f : H → ℝ) (xBar x : H) {h : ℝ}
    (hf : ContDiff ℝ 1 f) (hgrad : LipschitzWith L (∇ f))
    (hh : 0 < h) (hLh : (L : ℝ) * h ≤ 1) :
    f x ≤ quadraticallyRegularizedObjective (gradientAffineModel f xBar) (1 / h) xBar x := by
  have hcoeff : ((L : ℝ) / 2) ≤ (1 / h) / 2 :=
    div_le_div_of_nonneg_right ((le_div_iff₀ hh).2 hLh) (by norm_num)
  calc
    f x ≤ gradientAffineModel f xBar x + ((L : ℝ) / 2) * ‖x - xBar‖ ^ (2 : ℕ) :=
      taylor_upper_bound_of_contDiffOne_withLipschitzGradient hf hgrad xBar x
    _ ≤ quadraticallyRegularizedObjective (gradientAffineModel f xBar) (1 / h) xBar x := by
      rw [quadraticallyRegularizedObjective_apply]
      gcongr

/-- For a C¹ function `f` with globally `L`-Lipschitz gradient, the first-order Taylor model
at `x` minus `(L / 2) * ‖y - x‖ ^ 2` gives a lower bound for `f y`. -/
theorem gradientAffineModel_sub_le
    {L : NNReal} {f : H → ℝ} (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f)) (x y : H) :
    gradientAffineModel f x y - ((L : ℝ) / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  have h := (abs_le.mp (abs_sub_gradientAffineModel_le hf hgrad x y)).1
  linarith

/-- The first-order Taylor model of `f` at `xBar` is convex on every convex set `s`. -/
theorem _root_.firstOrderTaylorModelAt_convexOn
    (s : Set H) (hs : Convex ℝ s) (f : H → ℝ) (xBar : H) :
    ConvexOn ℝ s (gradientAffineModel f xBar) :=
  affineModelAt_convexOn s hs f (∇ f) xBar

/-- For nonzero `γ`, completing the square rewrites the quadratically regularized first-order
model at `xBar` as a constant plus `γ / 2` times the squared distance to the gradient step
`xBar - γ⁻¹ • ∇ f xBar`. -/
theorem _root_.gradient_quadratic_model_eq_completedSquare
    (f : H → ℝ) (xBar x : H) {γ : ℝ} (hγ : γ ≠ 0) :
    quadraticallyRegularizedObjective (gradientAffineModel f xBar) γ xBar x =
      f xBar + (γ / 2) * ‖x - (xBar - γ⁻¹ • ∇ f xBar)‖ ^ (2 : ℕ) -
        (1 / (2 * γ)) * ‖∇ f xBar‖ ^ (2 : ℕ) :=
  affineModelAt_regularized_eq_completedSquare f (∇ f) xBar x hγ

/-- The quadratic gradient model adds the correction `β / 2 * ‖y - x‖²` with positive curvature
`β` to the affine first-order model at `x`. -/
def gradientQuadraticModel (f : H → ℝ) (β : Set.Ioi (0 : ℝ)) (x : H) : H → ℝ :=
  fun y ↦ gradientAffineModel f x y + ((β : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ)

/-- For an everywhere differentiable convex function with `β`-Lipschitz gradient, the affine model
minorizes the function and the quadratic model of curvature `β` majorizes it pointwise. -/
theorem gradientModels_sandwich
    (f : H → ℝ) (β : Set.Ioi (0 : ℝ)) (x : H)
    (hDiff : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f)
    (hLip : LipschitzWith (Real.toNNReal (β : ℝ)) (∇ f)) :
    gradientAffineModel f x ≤ f ∧ f ≤ gradientQuadraticModel f β x := by
  constructor
  · intro y
    have hDeriv : HasFDerivAt f (toDual ℝ H (∇ f x)) x := by
      rw [toDual_gradient]
      exact (hDiff x).hasFDerivAt
    have hSupport :=
      hconv.firstOrder_of_hasFDerivAt hDeriv (Set.mem_univ x) (Set.mem_univ y)
    simpa only [firstOrderTaylorModelAt_apply, toDual_apply_apply] using hSupport
  · intro y
    have hSmooth : is_l_smooth_on f Set.univ (Real.toNNReal (β : ℝ)) :=
      is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr ⟨fun z _ ↦ hDiff z, hLip.lipschitzOnWith⟩
    have hβ : 0 ≤ (β : ℝ) := (show 0 < (β : ℝ) from β.property).le
    simpa only [gradientQuadraticModel, firstOrderTaylorModelAt_apply, Real.coe_toNNReal _ hβ,
      norm_sub_rev x y]
      using is_l_smooth_on_univ_descent_lemma hSmooth x y

/-- Both gradient models of an arbitrary function `f` agree with `f` at the base point `x`. -/
theorem gradientModels_eq_at_base
    (f : H → ℝ) (β : Set.Ioi (0 : ℝ)) (x : H) :
    gradientAffineModel f x x = f x ∧ gradientQuadraticModel f β x x = f x := by
  simp [gradientQuadraticModel]

/-- At the base point `x`, both gradient models of an arbitrary function `f` have Fréchet
derivative equal to the continuous linear functional corresponding to `∇ f x` under `toDual`. -/
theorem gradientModels_hasFDerivAt_base
    (f : H → ℝ) (β : Set.Ioi (0 : ℝ)) (x : H) :
    HasFDerivAt (gradientAffineModel f x) (toDual ℝ H (∇ f x)) x ∧
      HasFDerivAt (gradientQuadraticModel f β x) (toDual ℝ H (∇ f x)) x := by
  have hSub := hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) x
  have hAffine : HasFDerivAt (gradientAffineModel f x) (toDual ℝ H (∇ f x)) x := by
    have hLinear := (toDual ℝ H (∇ f x)).hasFDerivAt.comp x hSub
    have hAffineEq :
        (fun y ↦ f x + ⟪∇ f x, y - x⟫_ℝ) = gradientAffineModel f x := by
      funext y
      exact (firstOrderTaylorModelAt_apply f x y).symm
    rw [← hAffineEq]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, toDual_apply_apply]
      using hLinear.const_add (f x)
  have hSq : HasFDerivAt (fun y : H ↦ ‖y - x‖ ^ (2 : ℕ)) (0 : H →L[ℝ] ℝ) x := by
    simpa using hSub.norm_sq
  refine ⟨hAffine, ?_⟩
  change HasFDerivAt
    (gradientAffineModel f x + fun y ↦ ((β : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ))
    (toDual ℝ H (∇ f x)) x
  simpa only [smul_zero, add_zero]
    using hAffine.add (hSq.const_mul ((β : ℝ) / 2))

end

end ReasLib.Analysis.Convex
