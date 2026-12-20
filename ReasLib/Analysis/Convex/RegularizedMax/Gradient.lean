/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FirstOrder.Gradient
public import ReasLib.Analysis.Convex.RegularizedMax
public import ReasLib.Analysis.Convex.ClosedWithTopFunction
public import ReasLib.Analysis.Convex.RegularizedMaximizer
public import ReasLib.Analysis.Normed.Operator.Bilinear
import ReasLib.Analysis.Convex.StrongConvex.Seminorm
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivatives of prox-regularized maxima

When the penalized dual supremum is attained, strong convexity of the prox
term gives uniqueness and bounds how the maximizer moves with the primal
point. For positive smoothing weight `μ` and prox modulus `σ`, the
Fréchet derivative of the smoothed maximum is the coupling evaluated at
the maximizing dual point, and its Lipschitz constant is bounded by
`‖A‖ ^ 2 / (μ * σ)`. The module also treats derivatives within a primal
feasible set, differentiable offsets, and affine lower bounds obtained
from a selected maximizer.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 6.
* Yurii Nesterov, *Smooth minimization of non-smooth functions* (2005),
  Section 2.
-/

public section

universe u v

section

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [CompleteSpace E₁]

/-- Suppose `hatf` is convex on `Q₁` and its canonical within-set gradient is valid at
`xhat ∈ Q₁`. If `u` maximizes the penalized dual maximand at `xhat` on `Q₂`, with
`0 ≤ μ₂` and `0 ≤ d₂ u`, then the affine linearization using that gradient and the
coupling with `u` is bounded above by `hatf x + A x u - hatφ u` for every `x ∈ Q₁`. -/
theorem smoothedPrimalObjective_linearization_le_selected_dual_value
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    {Q₁ : Set E₁} {Q₂ : Set E₂} {hatf : E₁ → ℝ} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ}
    (hhatf_conv : ConvexOn ℝ Q₁ hatf) (hμ₂ : 0 ≤ μ₂)
    {x xhat : E₁} (hx : x ∈ Q₁) (hxhat : xhat ∈ Q₁) {u : E₂}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ xhat)
    (hhatf_grad : HasGradientWithinAt hatf (gradientWithin hatf Q₁ xhat) Q₁ xhat)
    (hd₂_nonneg : 0 ≤ d₂ u) :
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat +
      inner ℝ (gradientWithin hatf Q₁ xhat) (x - xhat) +
      A (x - xhat) u ≤
      hatf x + A x u - hatφ u := by
  -- Rewrite the smoothed objective at `xhat` by evaluating the supremum at the chosen maximizer.
  have hobjective :
      smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat =
        hatf xhat + (A xhat u - hatφ u - μ₂ * d₂ u) :=
    smoothedPrimalObjective_eq_of_mem_argmax A hu
  -- Convexity of `hatf` yields the supporting tangent-plane lower bound at the base point `xhat`.
  have hsupport :
      hatf xhat + inner ℝ (gradientWithin hatf Q₁ xhat) (x - xhat) ≤ hatf x :=
    hhatf_conv.lower_tangent_plane_of_hasGradientWithinAt xhat hxhat
      (gradientWithin hatf Q₁ xhat) hhatf_grad x hx
  have hsub : A (x - xhat) u = A x u - A xhat u := by
    rw [A.map_sub]
    rfl
  -- Linearity of `A` combines the exact objective value at `xhat` with the affine displacement
  -- term into the selected dual value at `x`.
  have hrepack :
      smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat +
          inner ℝ (gradientWithin hatf Q₁ xhat) (x - xhat) +
          A (x - xhat) u =
        (hatf xhat + inner ℝ (gradientWithin hatf Q₁ xhat) (x - xhat)) +
          (A x u - hatφ u - μ₂ * d₂ u) := by
    rw [hobjective, hsub]
    ring
  -- The prox penalty is nonnegative, so dropping it only increases the right-hand side.
  have hpenalty :
      A x u - hatφ u - μ₂ * d₂ u ≤ A x u - hatφ u :=
    sub_le_self _ (mul_nonneg hμ₂ hd₂_nonneg)
  calc
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat +
        inner ℝ (gradientWithin hatf Q₁ xhat) (x - xhat) +
        A (x - xhat) u =
      (hatf xhat + inner ℝ (gradientWithin hatf Q₁ xhat) (x - xhat)) +
        (A x u - hatφ u - μ₂ * d₂ u) := hrepack
    _ ≤ hatf x + (A x u - hatφ u) := add_le_add hsupport hpenalty
    _ = hatf x + A x u - hatφ u := by ring

end

section

open scoped Gradient

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- At a feasible dual maximizer `u` for the smoothed primal objective at `xhat ∈ Q₁`,
the affine linearization with the within-set gradient of `hatf` plus the inverse Riesz
image of `A.flip u` is bounded above by `hatf x + A x u - hatφ u` for `x ∈ Q₁`.
Here `hatf` is convex on `Q₁` and has its canonical within-set gradient at `xhat`,
and both the smoothing parameter `μ₂` and the penalty value `d₂ u` are nonnegative. -/
theorem smoothedPrimalObjectiveArgmax.linearization_le_dualValue
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} (hhatf_conv : ConvexOn ℝ Q₁ hatf)
    (hμ₂ : 0 ≤ μ₂) {u : E₂} {x xhat : E₁} (hx : x ∈ Q₁) (hxhat : xhat ∈ Q₁)
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ xhat)
    (hhatf_grad :
      HasGradientWithinAt hatf (gradientWithin hatf Q₁ xhat) Q₁ xhat)
    (hd₂_nonneg : 0 ≤ d₂ u) :
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat +
      inner ℝ
        (gradientWithin hatf Q₁ xhat +
          (InnerProductSpace.toDual ℝ E₁).symm (A.flip u))
        (x - xhat) ≤
      hatf x + A x u - hatφ u := by
  have hlinear :=
    smoothedPrimalObjective_linearization_le_selected_dual_value
      A hhatf_conv hμ₂ hx hxhat hu hhatf_grad hd₂_nonneg
  have hpair :
      inner ℝ
          ((InnerProductSpace.toDual ℝ E₁).symm (A.flip u))
          (x - xhat) =
        A (x - xhat) u := by
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply]
  rw [inner_add_left, hpair]
  simpa [add_assoc] using hlinear

/-- If the smoothed primal objective has within-set gradient
`gradientWithin hatf Q₁ xhat + (InnerProductSpace.toDual ℝ E₁).symm (A.flip u)`
at `xhat`, then its canonical `gradientWithin` equals that vector whenever
`UniqueDiffWithinAt ℝ Q₁ xhat`. -/
theorem smoothedPrimalObjective_gradientWithin_eq_add_dual
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} {u : E₂} {xhat : E₁}
    (hfμ₂_grad :
      HasGradientWithinAt (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂)
        (gradientWithin hatf Q₁ xhat +
          (InnerProductSpace.toDual ℝ E₁).symm (A.flip u)) Q₁ xhat)
    (hQ₁_unique : UniqueDiffWithinAt ℝ Q₁ xhat) :
    gradientWithin (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂) Q₁ xhat =
      gradientWithin hatf Q₁ xhat +
        (InnerProductSpace.toDual ℝ E₁).symm (A.flip u) := by
  simpa [gradientWithin] using
    congrArg ((InnerProductSpace.toDual ℝ E₁).symm)
      (hfμ₂_grad.hasFDerivWithinAt.fderivWithin hQ₁_unique)

/-- At a feasible dual maximizer `u` at `xhat ∈ Q₁`, the affine linearization
using the canonical within-set gradient of the smoothed primal objective is bounded
above by `hatf x + A x u - hatφ u` for `x ∈ Q₁`. The primal offset `hatf` is convex
on `Q₁` with its canonical within-set gradient at `xhat`, and `μ₂` and `d₂ u`
are nonnegative. The smoothed objective has within-set gradient given by the offset
gradient plus the inverse Riesz image of `A.flip u`, and `UniqueDiffWithinAt ℝ Q₁ xhat`
makes this the canonical gradient. -/
theorem smoothedPrimalObjectiveArgmax.gradientWithin_linearization_le_dualValue
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} (hhatf_conv : ConvexOn ℝ Q₁ hatf)
    (hμ₂ : 0 ≤ μ₂) {u : E₂} {x xhat : E₁} (hx : x ∈ Q₁) (hxhat : xhat ∈ Q₁)
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ xhat)
    (hhatf_grad :
      HasGradientWithinAt hatf (gradientWithin hatf Q₁ xhat) Q₁ xhat)
    (hfμ₂_grad :
      HasGradientWithinAt (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂)
        (gradientWithin hatf Q₁ xhat +
          (InnerProductSpace.toDual ℝ E₁).symm (A.flip u)) Q₁ xhat)
    (hQ₁_unique : UniqueDiffWithinAt ℝ Q₁ xhat)
    (hd₂_nonneg : 0 ≤ d₂ u) :
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat +
      inner ℝ
        (gradientWithin (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂) Q₁ xhat)
        (x - xhat) ≤
      hatf x + A x u - hatφ u := by
  rw [smoothedPrimalObjective_gradientWithin_eq_add_dual
    A hfμ₂_grad hQ₁_unique]
  exact
    smoothedPrimalObjectiveArgmax.linearization_le_dualValue
      A hhatf_conv hμ₂ hx hxhat hu hhatf_grad hd₂_nonneg

/-- At a feasible maximizer `uBar` of the zero-smoothing dual maximand at `xBar`, suppose
the gradient of the zero-offset objective `f = smoothedPrimalObjective A Qd 0 g 0 0` equals
the inverse Riesz image of `A.flip uBar`. Then its affine tangent expression at `xBar`
evaluates to `A x uBar - g uBar` for every `x`. -/
theorem smoothedPrimalObjectiveArgmax.tangent_eq_of_zero_smoothing
    {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂} {g : E₂ → ℝ}
    {xBar x : E₁} {uBar : E₂}
    (huBar : uBar ∈ smoothedPrimalObjectiveArgmax A Qd g 0 0 xBar)
    (hgrad :
      ∇ (smoothedPrimalObjective A Qd 0 g 0 0) xBar =
        (InnerProductSpace.toDual ℝ E₁).symm (A.flip uBar)) :
    smoothedPrimalObjective A Qd 0 g 0 0 xBar +
        inner ℝ (∇ (smoothedPrimalObjective A Qd 0 g 0 0) xBar) (x - xBar) =
      A x uBar - g uBar := by
  have hvalue := smoothedPrimalObjectiveArgmax.value_eq huBar
  have hvalue' :
      smoothedPrimalObjective A Qd 0 g 0 0 xBar = A xBar uBar - g uBar := by
    simpa [smoothedPrimalObjectiveMaximand] using hvalue
  have hpair :
      inner ℝ ((InnerProductSpace.toDual ℝ E₁).symm (A.flip uBar)) (x - xBar) =
        A (x - xBar) uBar := by
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply]
  rw [hgrad, hpair]
  calc
    smoothedPrimalObjective A Qd 0 g 0 0 xBar + A (x - xBar) uBar
        = (A xBar uBar - g uBar) + A (x - xBar) uBar := by rw [hvalue']
    _ = (A xBar uBar - g uBar) + (A x uBar - A xBar uBar) := by
          rw [A.map_sub]
          rfl
    _ = A x uBar - g uBar := by ring

end

section

open scoped Asymptotics

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The zero-offset smoothed objective is convex on the whole primal space under
the closed-convex penalty and strongly convex prox hypotheses with pointwise unique attainment.
Each fixed-optimizer slice is affine, and attainment allows their values to be compared. -/
theorem smoothedObjective_convex
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) (μ : ℝ)
    (hQ_nonempty : Q.Nonempty) (hQ_closed : IsClosed Q) (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x) :
    ConvexOn ℝ Set.univ (smoothedPrimalObjective A Q 0 phiHat d2 μ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  -- Evaluate the midpoint objective at its unique maximizer.
  rcases hargmax_unique z with ⟨uz, huz, _⟩
  rcases hargmax_unique x with ⟨ux, hux, _⟩
  rcases hargmax_unique y with ⟨uy, huy, _⟩
  rcases (mem_smoothedPrimalObjectiveArgmax_iff A Q phiHat d2 μ z uz).mp huz with
    ⟨huz_mem, _⟩
  rcases (mem_smoothedPrimalObjectiveArgmax_iff A Q phiHat d2 μ x ux).mp hux with
    ⟨_, hux_max⟩
  rcases (mem_smoothedPrimalObjectiveArgmax_iff A Q phiHat d2 μ y uy).mp huy with
    ⟨_, huy_max⟩
  have hslicewise :
      smoothedPrimalObjectiveMaximand A phiHat d2 μ z uz ≤
        a * smoothedPrimalObjectiveMaximand A phiHat d2 μ x uz +
          b * smoothedPrimalObjectiveMaximand A phiHat d2 μ y uz := by
    -- The fixed-maximizer slice is affine in `x`, hence convex.
    simpa [z] using
      (smoothedPrimalObjectiveMaximand_convexOn A phiHat d2 μ uz).2
        (by simp) (by simp) ha hb hab
  have hupper_x :
      smoothedPrimalObjectiveMaximand A phiHat d2 μ x uz ≤
        smoothedPrimalObjective A Q 0 phiHat d2 μ x := by
    -- Compare the selected point `uz` with the actual maximizer at `x`.
    have hmax := (isMaxOn_iff.mp hux_max) uz huz_mem
    rw [smoothedPrimalObjectiveArgmax.value_eq hux]
    exact hmax
  have hupper_y :
      smoothedPrimalObjectiveMaximand A phiHat d2 μ y uz ≤
        smoothedPrimalObjective A Q 0 phiHat d2 μ y := by
    -- The same comparison works at `y`.
    have hmax := (isMaxOn_iff.mp huy_max) uz huz_mem
    rw [smoothedPrimalObjectiveArgmax.value_eq huy]
    exact hmax
  -- Assemble the convexity inequality from the attained-value identity at `z`.
  rw [smoothedPrimalObjectiveArgmax.value_eq huz]
  exact hslicewise.trans <| add_le_add (mul_le_mul_of_nonneg_left hupper_x ha)
    (mul_le_mul_of_nonneg_left hupper_y hb)

/-- With a convex penalty, a unit-strongly convex prox function and `μ > 0`, a feasible
maximizer selection on `Q₁` bounds the zero-offset objective's first-order remainder by
`((1 / μ) * ‖A‖ ^ 2) * ‖y - x‖ ^ 2` for `x, y ∈ Q₁`. -/
lemma smoothedObjective_remainder_norm_le_on
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₁ : Set E₁} {Q : Set E₂}
    {phiHat d2 : E₂ → ℝ} {μ : ℝ} {uMu : E₁ → E₂}
    (hphi : ConvexOn ℝ Q phiHat)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (huMu : ∀ ⦃x : E₁⦄, x ∈ Q₁ → uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    {x y : E₁} (hx : x ∈ Q₁) (hy : y ∈ Q₁) :
    ‖smoothedPrimalObjective A Q 0 phiHat d2 μ y -
        smoothedPrimalObjective A Q 0 phiHat d2 μ x -
        (A.flip (uMu x)) (y - x)‖ ≤
      ((1 / μ) * ‖A‖ ^ (2 : ℕ)) * ‖y - x‖ ^ (2 : ℕ) := by
  rcases (mem_smoothedPrimalObjectiveArgmax_iff A Q phiHat d2 μ x (uMu x)).mp (huMu hx) with
    ⟨hux_mem, hux_max⟩
  rcases (mem_smoothedPrimalObjectiveArgmax_iff A Q phiHat d2 μ y (uMu y)).mp (huMu hy) with
    ⟨huy_mem, huy_max⟩
  let remainder : ℝ :=
    smoothedPrimalObjective A Q 0 phiHat d2 μ y -
      smoothedPrimalObjective A Q 0 phiHat d2 μ x -
      (A.flip (uMu x)) (y - x)
  have hshift (u : E₂) :
      smoothedPrimalObjectiveMaximand A phiHat d2 μ y u =
        smoothedPrimalObjectiveMaximand A phiHat d2 μ x u + A (y - x) u := by
    simp only [smoothedPrimalObjectiveMaximand, map_sub, sub_apply]
    ring
  have hvalue_x := smoothedPrimalObjectiveArgmax.value_eq (huMu hx)
  have hvalue_y := smoothedPrimalObjectiveArgmax.value_eq (huMu hy)
  have hnonneg : 0 ≤ remainder := by
    have hcompare :
        smoothedPrimalObjectiveMaximand A phiHat d2 μ y (uMu x) ≤
          smoothedPrimalObjectiveMaximand A phiHat d2 μ y (uMu y) :=
      (isMaxOn_iff.mp huy_max) (uMu x) hux_mem
    -- Rewrite the remainder as the selected value gap at `y`.
    have hremainder_eq :
        remainder =
          smoothedPrimalObjectiveMaximand A phiHat d2 μ y (uMu y) -
            smoothedPrimalObjectiveMaximand A phiHat d2 μ y (uMu x) := by
      unfold remainder
      rw [hvalue_y, hvalue_x, ContinuousLinearMap.flip_apply, hshift (uMu x)]
      ring
    rw [hremainder_eq]
    exact sub_nonneg.mpr hcompare
  have hupper :
      remainder ≤ A (y - x) (uMu y - uMu x) := by
    have hcompare :
        smoothedPrimalObjectiveMaximand A phiHat d2 μ x (uMu y) ≤
          smoothedPrimalObjectiveMaximand A phiHat d2 μ x (uMu x) :=
      (isMaxOn_iff.mp hux_max) (uMu y) huy_mem
    -- Compare the `y` optimizer against the `x` slice and isolate the affine discrepancy.
    have hremainder_eq :
        remainder =
          smoothedPrimalObjectiveMaximand A phiHat d2 μ x (uMu y) +
              A (y - x) (uMu y) -
            smoothedPrimalObjectiveMaximand A phiHat d2 μ x (uMu x) -
              A (y - x) (uMu x) := by
      unfold remainder
      rw [hvalue_y, hvalue_x, ContinuousLinearMap.flip_apply, hshift (uMu y)]
    rw [hremainder_eq]
    have hmap_sub : A (y - x) (uMu y - uMu x) = A (y - x) (uMu y) - A (y - x) (uMu x) := by
      rw [map_sub]
    rw [hmap_sub]
    linarith
  -- Control the scalar remainder by the operator norm of `A` and the selector Lipschitz bound.
  calc
    ‖smoothedPrimalObjective A Q 0 phiHat d2 μ y -
        smoothedPrimalObjective A Q 0 phiHat d2 μ x -
        (A.flip (uMu x)) (y - x)‖ = ‖remainder‖ := by
          dsimp [remainder]
    _ = remainder := Real.norm_of_nonneg hnonneg
    _ ≤ ‖A (y - x) (uMu y - uMu x)‖ := le_trans hupper (le_abs_self _)
    _ ≤ ‖A (y - x)‖ * ‖uMu y - uMu x‖ := by
          simpa using (A (y - x)).le_opNorm (uMu y - uMu x)
    _ ≤ (‖A‖ * ‖y - x‖) * (((1 / μ) * ‖A‖) * ‖y - x‖) :=
      mul_le_mul (A.le_opNorm (y - x))
        (smoothedPrimalObjectiveArgmax.selected_norm_sub_le_on A hphi hd2_strong hμ huMu hy hx)
        (norm_nonneg _) (mul_nonneg A.opNorm_nonneg (norm_nonneg _))
    _ = ((1 / μ) * ‖A‖ ^ (2 : ℕ)) * ‖y - x‖ ^ (2 : ℕ) := by ring

/-- For a convex penalty and a unit-strongly convex prox function with `μ₂ > 0`,
if `uμ₂` selects a feasible maximizer on `Q₁`, the zero-offset smoothed objective has
Fréchet derivative `A.flip (uμ₂ x)` within `Q₁` at each `x ∈ Q₁`. -/
lemma smoothedObjective_hasFDerivWithinAt
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} {uμ₂ : E₁ → E₂}
    (hhatφ : ConvexOn ℝ Q₂ hatφ)
    (hd₂ : StrongConvexOn Q₂ 1 d₂)
    (hμ₂ : 0 < μ₂)
    (huμ₂ : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      uμ₂ x ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x)
    {x : E₁} (hx : x ∈ Q₁) :
    HasFDerivWithinAt (smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ₂)
      (A.flip (uμ₂ x)) Q₁ x := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  have hbigO :
      (fun y : E₁ ↦
        smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ₂ y -
          smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ₂ x -
          (A.flip (uμ₂ x)) (y - x)) =O[nhdsWithin x Q₁]
        (fun y : E₁ ↦ (‖y - x‖ ^ (2 : ℕ) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound ((1 / μ₂) * ‖A‖ ^ (2 : ℕ)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hpow_nonneg : 0 ≤ (‖y - x‖ ^ (2 : ℕ) : ℝ) := by
      positivity
    simpa only [Real.norm_of_nonneg hpow_nonneg] using
      smoothedObjective_remainder_norm_le_on
        A hhatφ hd₂ hμ₂ huμ₂ hx hy
  exact hbigO.trans_isLittleO
    ((Asymptotics.isLittleO_pow_sub_sub x one_lt_two).mono nhdsWithin_le_nhds)

variable
  (A : E₁ →L[ℝ] StrongDual ℝ E₂)
  (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
  (uMu : E₁ → E₂)

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/-- After applying `A.flip`, the feasible maximizer selection satisfies the
pointwise norm bound with constant `(1 / μ) * ‖A‖ ^ 2`. -/
private lemma selectedArgmaxDualTerm_norm_sub_le
    (hphi : ConvexOn ℝ Q phiHat)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (huMu : ∀ x, uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (x y : E₁) :
    ‖A.flip (uMu x) - A.flip (uMu y)‖ ≤
      ((1 / μ) * ‖A‖ ^ (2 : ℕ)) * ‖x - y‖ := by
  calc
    ‖A.flip (uMu x) - A.flip (uMu y)‖ = ‖A.flip (uMu x - uMu y)‖ := by
      rw [← A.flip.map_sub]
    _ ≤ ‖A.flip‖ * ‖uMu x - uMu y‖ := A.flip.le_opNorm (uMu x - uMu y)
    _ = ‖A‖ * ‖uMu x - uMu y‖ := by rw [ContinuousLinearMap.opNorm_flip]
    _ ≤ ‖A‖ * (((1 / μ) * ‖A‖) * ‖x - y‖) := by
      exact mul_le_mul_of_nonneg_left
        (smoothedPrimalObjectiveArgmax.selected_norm_sub_le A Q phiHat d2 uMu
          hphi hd2_strong hμ huMu x y) (norm_nonneg A)
    _ = ((1 / μ) * ‖A‖ ^ (2 : ℕ)) * ‖x - y‖ := by ring_nf

/-- Under the closed-convex penalty and strongly convex prox hypotheses with
pointwise unique attainment, the smoothed objective has Fréchet derivative
`A.flip (uMu x)` at `x` for a feasible maximizer selection `uMu`. The quadratic
remainder estimate gives the required little-o bound. -/
theorem nesterovSmoothedObjective_hasFDerivAt
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ y, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ y)
    (huMu : ∀ y, uMu y ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ y)
    (x : E₁) :
    HasFDerivAt (smoothedPrimalObjective A Q 0 phiHat d2 μ) (A.flip (uMu x)) x := by
  have hphi : ConvexOn ℝ Q phiHat := by
    simpa only [withTopRealPart, Function.comp_def, WithTop.untop₀_coe] using
      hphi_closed.convexOn_withTopRealPart
  exact hasFDerivWithinAt_univ.mp <|
    smoothedObjective_hasFDerivWithinAt A (Q₁ := Set.univ)
      hphi hd2_strong hμ (fun {y} _ ↦ huMu y) (Set.mem_univ x)

/-- Under the closed-convex penalty and strongly convex prox hypotheses with
pointwise unique attainment, the derivative field `x ↦ A.flip (uMu x)` of a
feasible maximizer selection is Lipschitz with constant `(1 / μ) * ‖A‖ ^ 2`. -/
theorem smoothedObjective_gradient_lipschitz
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (huMu : ∀ x, uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x) :
    LipschitzWith (Real.toNNReal ((1 / μ) * ‖A‖ ^ (2 : ℕ))) (fun x ↦ A.flip (uMu x)) := by
  have hphi : ConvexOn ℝ Q phiHat := by
    simpa only [withTopRealPart, Function.comp_def, WithTop.untop₀_coe] using
      hphi_closed.convexOn_withTopRealPart
  refine LipschitzWith.of_dist_le' ?_
  intro x y
  -- Compose the selector Lipschitz estimate with the continuous linear map `A.flip`.
  simpa only [dist_eq_norm] using
    selectedArgmaxDualTerm_norm_sub_le A Q phiHat d2 uMu hphi hd2_strong hμ huMu x y

/-- The smoothed objective is continuously differentiable under the closed-convex
penalty and strongly convex prox hypotheses with pointwise unique attainment.
The pointwise maximizers give a Lipschitz derivative field. -/
theorem smoothedObjective_contDiff
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x) :
    ContDiff ℝ 1 (smoothedPrimalObjective A Q 0 phiHat d2 μ) := by
  classical
  let uSel : E₁ → E₂ := fun x ↦ Classical.choose (hargmax_unique x)
  have huSel : ∀ x, uSel x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x := by
    intro x
    exact (Classical.choose_spec (hargmax_unique x)).1
  have hgrad_lip :
      LipschitzWith (Real.toNNReal ((1 / μ) * ‖A‖ ^ (2 : ℕ))) (fun x ↦ A.flip (uSel x)) :=
    smoothedObjective_gradient_lipschitz A Q phiHat d2 uSel hQ_nonempty hQ_closed hQ_convex
      hphi_closed hd2_contDiff hd2_strong hμ hargmax_unique huSel
  -- Recover `C¹` regularity from the continuous derivative field and the pointwise derivative
  -- formula already proved for the chosen selector.
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun x ↦ A.flip (uSel x), hgrad_lip.continuous, ?_⟩
  intro x
  exact nesterovSmoothedObjective_hasFDerivAt A Q phiHat d2 uSel hQ_nonempty hQ_closed hQ_convex
    hphi_closed hd2_contDiff hd2_strong hμ hargmax_unique huSel x

/-- Let `Q` be nonempty, closed, and convex, let `phiHat` be proper closed convex
on `Q`, and let `d2` be continuously differentiable and unit-strongly convex on `Q`.
For `μ > 0`, assume the penalized dual maximand has a unique feasible maximizer
at each `x`, selected by `uMu`. The zero-offset smoothed objective attains its
value at `uMu x`, is convex and continuously differentiable on the whole primal
space, and has Fréchet derivative `A.flip (uMu x)`. This derivative field is
Lipschitz with constant `(1 / μ) * ‖A‖ ^ 2`. -/
theorem smoothedObjective_properties
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (huMu : ∀ x, uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x) :
    (∀ x,
        smoothedPrimalObjective A Q 0 phiHat d2 μ x =
          smoothedPrimalObjectiveMaximand A phiHat d2 μ x (uMu x)) ∧
      ConvexOn ℝ Set.univ (smoothedPrimalObjective A Q 0 phiHat d2 μ) ∧
      ContDiff ℝ 1 (smoothedPrimalObjective A Q 0 phiHat d2 μ) ∧
      (∀ x, HasFDerivAt (smoothedPrimalObjective A Q 0 phiHat d2 μ) (A.flip (uMu x)) x) ∧
      LipschitzWith (Real.toNNReal ((1 / μ) * ‖A‖ ^ (2 : ℕ))) (fun x ↦ A.flip (uMu x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    -- Evaluate the objective at the chosen source-facing maximizer.
    exact smoothedPrimalObjectiveArgmax.value_eq (huMu x)
  · -- The whole-space smoothed objective is convex.
    exact smoothedObjective_convex A Q phiHat d2 μ hQ_nonempty hQ_closed hQ_convex
      hphi_closed hd2_contDiff hd2_strong hμ hargmax_unique
  · -- The derivative field is continuous, so the smoothed objective is `C¹`.
    exact smoothedObjective_contDiff A Q phiHat d2 hQ_nonempty hQ_closed hQ_convex
      hphi_closed hd2_contDiff hd2_strong hμ hargmax_unique
  · intro x
    -- The chosen maximizer identifies the Fréchet derivative at `x`.
    exact nesterovSmoothedObjective_hasFDerivAt A Q phiHat d2 uMu hQ_nonempty hQ_closed hQ_convex
      hphi_closed hd2_contDiff hd2_strong hμ hargmax_unique huMu x
  · -- The derivative field is globally Lipschitz with the textbook constant.
    exact smoothedObjective_gradient_lipschitz A Q phiHat d2 uMu hQ_nonempty hQ_closed hQ_convex
      hphi_closed hd2_contDiff hd2_strong hμ hargmax_unique huMu

end

section

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- For a convex penalty, unit-strongly convex prox function, and `μ₂ > 0`, the Riesz
representatives of `A.flip (uμ₂ x)` for a feasible maximizer selection on `Q₁`
satisfy the displacement bound with constant `(1 / μ₂) * ‖A‖²` on `Q₁`. -/
private lemma selectedArgmaxDualVector_norm_sub_le_on
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} {uμ₂ : E₁ → E₂}
    (hhatφ : ConvexOn ℝ Q₂ hatφ)
    (hd₂ : StrongConvexOn Q₂ 1 d₂)
    (hμ₂ : 0 < μ₂)
    (huμ₂ : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      uμ₂ x ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x)
    {x y : E₁} (hx : x ∈ Q₁) (hy : y ∈ Q₁) :
    ‖(InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ x)) -
        (InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ y))‖ ≤
      ((1 / μ₂) * ‖A‖ ^ (2 : ℕ)) * ‖x - y‖ := by
  calc
    ‖(InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ x)) -
        (InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ y))‖ =
      ‖A.flip (uμ₂ x) - A.flip (uμ₂ y)‖ := by
        rw [← LinearIsometryEquiv.map_sub]
        simpa using
          (InnerProductSpace.toDual ℝ E₁).symm.norm_map
            (A.flip (uμ₂ x) - A.flip (uμ₂ y))
    _ = ‖A.flip (uμ₂ x - uμ₂ y)‖ := by
      rw [← A.flip.map_sub]
    _ ≤ ‖A.flip‖ * ‖uμ₂ x - uμ₂ y‖ := A.flip.le_opNorm (uμ₂ x - uμ₂ y)
    _ = ‖A‖ * ‖uμ₂ x - uμ₂ y‖ := by
      rw [ContinuousLinearMap.opNorm_flip]
    _ ≤ ‖A‖ * ((((1 / μ₂) * ‖A‖) * ‖x - y‖)) := by
      exact mul_le_mul_of_nonneg_left
        (smoothedPrimalObjectiveArgmax.selected_norm_sub_le_on A hhatφ hd₂ hμ₂ huμ₂ hx hy)
        (norm_nonneg A)
    _ = ((1 / μ₂) * ‖A‖ ^ (2 : ℕ)) * ‖x - y‖ := by
      ring_nf

/-- If `μ₂ > 0`, `hatφ` is convex and `d₂` is unit-strongly convex on `Q₂`, then
a feasible maximizer selection `uμ₂` on `Q₁` is unique at every point of `Q₁`.
If `gradHatf` is a within-gradient field for `hatf` on `Q₁`, then adding the Riesz
representative of `A.flip (uμ₂ x)` gives a within-gradient of the smoothed objective
at `x ∈ Q₁`. -/
theorem smoothedPrimalObjective_argmax_unique_and_hasGradientWithinAt
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {gradHatf : E₁ → E₁} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ}
    (hμ₂ : 0 < μ₂)
    (hhatφ : ConvexOn ℝ Q₂ hatφ)
    (hd₂ : StrongConvexOn Q₂ 1 d₂)
    (hhatf_grad : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      HasGradientWithinAt hatf (gradHatf x) Q₁ x)
    {uμ₂ : E₁ → E₂}
    (huμ₂ : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      uμ₂ x ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x) :
    (∀ ⦃x : E₁⦄, x ∈ Q₁ → ∀ ⦃u : E₂⦄,
      u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x → u = uμ₂ x) ∧
    (∀ ⦃x : E₁⦄, x ∈ Q₁ →
      HasGradientWithinAt
        (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂)
        (gradHatf x +
          (InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ x)))
        Q₁ x) := by
  refine ⟨?_, ?_⟩
  · intro x hx u hu
    -- Unpack both feasible maximizers and apply uniqueness for the regularized objective.
    rcases (mem_smoothedPrimalObjectiveArgmax_iff A Q₂ hatφ d₂ μ₂ x u).mp hu with
      ⟨hu_mem, hu_max⟩
    rcases (mem_smoothedPrimalObjectiveArgmax_iff A Q₂ hatφ d₂ μ₂ x (uμ₂ x)).mp (huμ₂ hx) with
      ⟨huμ₂_mem, huμ₂_max⟩
    unfold smoothedPrimalObjectiveMaximand at hu_max huμ₂_max
    exact ReasLib.Convex.eq_of_isMaxOn_regularizedLinear (A x) hhatφ hd₂ hμ₂ hu_mem huμ₂_mem
      hu_max huμ₂_max
  · intro x hx
    -- Combine the given within-gradient of `hatf` with the zero-part derivative on `Q₁`.
    have hzero :
        HasFDerivWithinAt (smoothedPrimalObjective A Q₂ (fun _ : E₁ ↦ 0) hatφ d₂ μ₂)
          (A.flip (uμ₂ x)) Q₁ x :=
      smoothedObjective_hasFDerivWithinAt
        A hhatφ hd₂ hμ₂ huμ₂ hx
    have hsum :
        HasFDerivWithinAt
          (fun y ↦ hatf y + smoothedPrimalObjective A Q₂ (fun _ : E₁ ↦ 0) hatφ d₂ μ₂ y)
          ((InnerProductSpace.toDual ℝ E₁) (gradHatf x) + A.flip (uμ₂ x)) Q₁ x :=
      (hhatf_grad hx).hasFDerivWithinAt.add hzero
    have hfield :
        (InnerProductSpace.toDual ℝ E₁).symm
            ((InnerProductSpace.toDual ℝ E₁) (gradHatf x) + A.flip (uμ₂ x)) =
          gradHatf x + (InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ x)) := by
      rw [LinearIsometryEquiv.map_add]
      simp
    -- Rewrite the summed derivative back to the stated smoothed objective and vector field.
    have hobjective : smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ =
        (fun y ↦ hatf y + smoothedPrimalObjective A Q₂ (fun _ : E₁ ↦ 0) hatφ d₂ μ₂ y) := by
      funext y
      simp only [smoothedPrimalObjective_apply, zero_add]
    rw [hobjective, ← hfield]
    exact hsum.hasGradientWithinAt

/-- If `μ₂ > 0`, `hatφ` is convex and `d₂` is unit-strongly convex on `Q₂`, then a
feasible maximizer selection `uμ₂` on `Q₁` contributes at most `‖A‖² / μ₂` to the
Lipschitz constant of the smoothed objective's within-gradient field on `Q₁`.
The offset within-gradient field `gradHatf` contributes its Lipschitz constant `Lhatf`. -/
theorem smoothedPrimalObjective_gradientWithin_lipschitzOn
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {gradHatf : E₁ → E₁} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} {Lhatf : NNReal}
    (hμ₂ : 0 < μ₂)
    (hhatφ : ConvexOn ℝ Q₂ hatφ)
    (hd₂ : StrongConvexOn Q₂ 1 d₂)
    (hhatf_grad : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      HasGradientWithinAt hatf (gradHatf x) Q₁ x)
    {uμ₂ : E₁ → E₂}
    (huμ₂ : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      uμ₂ x ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x)
    (hhatf_lipschitz : LipschitzOnWith Lhatf gradHatf Q₁) :
    LipschitzOnWith
      (Lhatf + Real.toNNReal ((1 / μ₂) * ‖A‖ ^ (2 : ℕ)))
      (fun x ↦ gradHatf x +
        (InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ x))) Q₁ := by
  have hdual : LipschitzOnWith (Real.toNNReal ((1 / μ₂) * ‖A‖ ^ (2 : ℕ)))
      (fun x ↦ (InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ x))) Q₁ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hconst_nonneg : 0 ≤ (1 / μ₂) * ‖A‖ ^ (2 : ℕ) := by positivity
    simpa only [dist_eq_norm, Real.coe_toNNReal _ hconst_nonneg] using
      selectedArgmaxDualVector_norm_sub_le_on A hhatφ hd₂ hμ₂ huμ₂ hx hy
  intro x hx y hy
  refine (edist_add_add_le _ _ _ _).trans ?_
  simpa only [ENNReal.coe_add, add_mul] using
    add_le_add (hhatf_lipschitz hx hy) (hdual hx hy)

end

section

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

variable {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Q : Set E₂} {s : Set E₁}
  {φ d : E₂ → ℝ} {μ σ : ℝ} {uμ : E₁ → E₂} {f : E₁ → ℝ}

private theorem regularizedMax_normalize_strongConvex
    (hσ : 0 < σ) (hd : StrongConvexOn Q σ d) :
    StrongConvexOn Q 1 (σ⁻¹ • d) := by
  refine ⟨hd.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := mul_le_mul_of_nonneg_left (hd.2 hx hy ha hb hab)
    (inv_nonneg.mpr hσ.le)
  simp only [smul_eq_mul] at h
  change σ⁻¹ * d (a • x + b • y) ≤
    a * (σ⁻¹ * d x) + b * (σ⁻¹ * d y) - a * b * (1 / 2 * ‖x - y‖ ^ 2)
  have hcancel : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hσ.ne'
  calc
    _ ≤ σ⁻¹ * (a * d x + b * d y - a * b * (σ / 2 * ‖x - y‖ ^ 2)) := h
    _ = _ := by
      calc
        _ = a * (σ⁻¹ * d x) + b * (σ⁻¹ * d y) -
              (σ⁻¹ * σ) * (a * b * (1 / 2 * ‖x - y‖ ^ 2)) := by ring
        _ = _ := by rw [hcancel, one_mul]

private theorem regularizedMax_normalize_maximand
    (hσ : 0 < σ) (x : E₁) :
    smoothedPrimalObjectiveMaximand A φ (σ⁻¹ • d) (μ * σ) x =
      smoothedPrimalObjectiveMaximand A φ d μ x := by
  funext z
  simp only [smoothedPrimalObjectiveMaximand, Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc μ σ, ← mul_assoc σ, mul_inv_cancel₀ hσ.ne', one_mul]

private theorem regularizedMax_add_offset :
    smoothedPrimalObjective A Q f φ d μ = f + smoothedPrimalObjective A Q 0 φ d μ := by
  funext z
  simp only [Pi.add_apply, smoothedPrimalObjective_apply, Pi.zero_apply, zero_add]

/-- For a convex penalty, a `σ`-strongly convex prox function, positive `μ` and `σ`,
and a feasible maximizer selection at every point, the Fréchet derivative is the
sum of the offset derivative and the transpose at the selected maximizer. -/
theorem smoothedPrimalObjective_hasFDerivAt_of_argmax
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (hφ : ConvexOn ℝ Q φ)
    (hd : StrongConvexOn Q σ d) (hμ : 0 < μ) (hσ : 0 < σ)
    (hu : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q φ d μ x)
    {x : E₁} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (smoothedPrimalObjective A Q f φ d μ)
      (fderiv ℝ f x + A.flip (uμ x)) x := by
  have hnorm (z : E₁) :
      uμ z ∈ smoothedPrimalObjectiveArgmax A Q φ (σ⁻¹ • d) (μ * σ) z := by
    simpa only [mem_smoothedPrimalObjectiveArgmax_iff,
      regularizedMax_normalize_maximand (A := A) (φ := φ) (d := d) (μ := μ) hσ z] using hu z
  have hzero := (smoothedObjective_hasFDerivWithinAt A (Q₁ := Set.univ) hφ
    (regularizedMax_normalize_strongConvex hσ hd) (mul_pos hμ hσ)
    (fun {_} _ => hnorm _) (x := x) (Set.mem_univ x))
  have heq :
      smoothedPrimalObjective A Q 0 φ (σ⁻¹ • d) (μ * σ) =
        smoothedPrimalObjective A Q 0 φ d μ := by
    funext z
    rw [smoothedPrimalObjective_apply, smoothedPrimalObjective_apply,
      regularizedMax_normalize_maximand hσ z]
  rw [heq] at hzero
  rw [regularizedMax_add_offset]
  exact hf.hasFDerivAt.add (hasFDerivWithinAt_univ.mp hzero)

/-- If the offset is differentiable on `s` with Fréchet derivative Lipschitz constant
`M ≥ 0`, the derivative of the smoothed objective is Lipschitz on `s` with constant
`M + ‖A‖² / (μ * σ)` under the positive-modulus and feasible maximizer hypotheses. -/
theorem smoothedPrimalObjective_lipschitzOn_fderiv_of_argmax
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (hφ : ConvexOn ℝ Q φ)
    (hd : StrongConvexOn Q σ d) (hμ : 0 < μ) (hσ : 0 < σ)
    (hu : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q φ d μ x)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hLip : LipschitzOnWith (Real.toNNReal M) (fderiv ℝ f) s) :
    LipschitzOnWith (Real.toNNReal (M + (1 / (μ * σ)) * ‖A‖ ^ 2))
      (fderiv ℝ (smoothedPrimalObjective A Q f φ d μ)) s := by
  let K : ℝ := (1 / (μ * σ)) * ‖A‖ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hnorm (z : E₁) :
      uμ z ∈ smoothedPrimalObjectiveArgmax A Q φ (σ⁻¹ • d) (μ * σ) z := by
    simpa only [mem_smoothedPrimalObjectiveArgmax_iff,
      regularizedMax_normalize_maximand (A := A) (φ := φ) (d := d) (μ := μ) hσ z] using hu z
  have hflip : LipschitzOnWith (Real.toNNReal K) (fun z => A.flip (uμ z)) s := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK, ← map_sub]
    calc
      _ ≤ ‖A‖ * ‖uμ x - uμ y‖ := A.norm_flip_apply_le_opNorm _
      _ ≤ ‖A‖ * (((1 / (μ * σ)) * ‖A‖) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left
          (smoothedPrimalObjectiveArgmax.selected_norm_sub_le_on A hφ
            (regularizedMax_normalize_strongConvex hσ hd) (mul_pos hμ hσ)
            (fun {_} _ => hnorm _) hx hy) A.opNorm_nonneg
      _ = K * ‖x - y‖ := by dsimp [K]; ring
  have hsum := hLip.add hflip
  rw [← Real.toNNReal_add hM hK] at hsum
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  rw [(smoothedPrimalObjective_hasFDerivAt_of_argmax A hφ hd hμ hσ hu (hf x hx)).fderiv,
    (smoothedPrimalObjective_hasFDerivAt_of_argmax A hφ hd hμ hσ hu (hf y hy)).fderiv]
  exact hsum.dist_le_mul x hx y hy

/-- Adding an attained supremum of the penalized affine slices to an offset
convex on `s` gives a convex function on `s`. -/
theorem smoothedPrimalObjective_convexOn_of_argmax
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (hf : ConvexOn ℝ s f)
    (hu : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q φ d μ x) :
    ConvexOn ℝ s (smoothedPrimalObjective A Q f φ d μ) := by
  have hzero : ConvexOn ℝ s (smoothedPrimalObjective A Q 0 φ d μ) := by
    refine ⟨hf.1, ?_⟩
    intro x hx y hy a b ha hb hab
    let z := a • x + b • y
    have huz := (mem_smoothedPrimalObjectiveArgmax_iff A Q φ d μ z (uμ z)).mp (hu z)
    have hle (w : E₁) :
        smoothedPrimalObjectiveMaximand A φ d μ w (uμ z) ≤
          smoothedPrimalObjective A Q 0 φ d μ w := by
      rw [smoothedPrimalObjectiveArgmax.value_eq (hu w)]
      exact (isMaxOn_iff.mp (hu w).2) _ huz.1
    change smoothedPrimalObjective A Q 0 φ d μ z ≤ _
    rw [smoothedPrimalObjectiveArgmax.value_eq (hu z)]
    exact ((smoothedPrimalObjectiveMaximand_convexOn A φ d μ (uμ z)).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hle x) ha)
        (mul_le_mul_of_nonneg_left (hle y) hb))
  rw [regularizedMax_add_offset]
  exact hf.add hzero

/-- The tangent intercept of the zero-offset smoothed objective equals the
negative penalty and prox contribution at the selected maximizer. -/
theorem smoothedPrimalObjective_sub_fderiv_apply_of_argmax
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (hφ : ConvexOn ℝ Q φ)
    (hd : StrongConvexOn Q σ d) (hμ : 0 < μ) (hσ : 0 < σ)
    (hu : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q φ d μ x) (x : E₁) :
    smoothedPrimalObjective A Q 0 φ d μ x -
        fderiv ℝ (smoothedPrimalObjective A Q 0 φ d μ) x x =
      -φ (uμ x) - μ * d (uμ x) := by
  have hdzero : DifferentiableAt ℝ (0 : E₁ → ℝ) x := differentiableAt_const _
  rw [(smoothedPrimalObjective_hasFDerivAt_of_argmax A hφ hd hμ hσ hu hdzero).fderiv,
    smoothedPrimalObjectiveArgmax.value_eq (hu x)]
  simp [smoothedPrimalObjectiveMaximand, ContinuousLinearMap.flip_apply]
  ring

/-- At a point `y` in the convex offset domain, the tangent of the smoothed
objective at `y` evaluated at `x` is at most the offset at `x` plus the
unpenalized slice through the maximizer selected at `y`. Here the prox function
is nonnegative on the dual feasible set. -/
theorem smoothedPrimalObjective_linearization_le_of_argmax
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (hφ : ConvexOn ℝ Q φ)
    (hd : StrongConvexOn Q σ d) (hμ : 0 < μ) (hσ : 0 < σ)
    (hu : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q φ d μ x)
    (hd₀ : ∀ z ∈ Q, 0 ≤ d z) (hf : ConvexOn ℝ s f)
    {x y : E₁} (hx : x ∈ s) (hy : y ∈ s) (hfy : DifferentiableAt ℝ f y) :
    smoothedPrimalObjective A Q f φ d μ y +
        fderiv ℝ (smoothedPrimalObjective A Q f φ d μ) y (x - y) ≤
      f x + A x (uμ y) - φ (uμ y) := by
  have hsupport := hf.firstOrder_of_hasFDerivAt hfy.hasFDerivAt hy hx
  have hpen := mul_nonneg hμ.le (hd₀ _ (hu y).1)
  rw [(smoothedPrimalObjective_hasFDerivAt_of_argmax A hφ hd hμ hσ hu hfy).fderiv,
    smoothedPrimalObjective_eq_of_mem_argmax A (hu y)]
  simp only [add_apply, ContinuousLinearMap.flip_apply, map_sub, sub_apply]
  simp only [map_sub] at hsupport
  linarith

end

section

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private theorem regularizedMax_zero_eq (Q : Set E₂) (A : E₁ →L[ℝ] (E₂ →L[ℝ] ℝ))
    (φ d : E₂ → ℝ) (μ : ℝ) :
    smoothedPrimalObjective A Q 0 φ d μ = SmoothedMaxFunction Q A φ d μ := by
  funext x
  rw [smoothedPrimalObjective_apply, Pi.zero_apply, zero_add]
  rfl

private theorem regularizedMax_zero_convex (Q : Set E₂) (A : E₁ →L[ℝ] (E₂ →L[ℝ] ℝ))
    (φ d : E₂ → ℝ) (μ : ℝ) (uμ : E₁ → E₂)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q φ d μ x) :
    ConvexOn ℝ Set.univ (SmoothedMaxFunction Q A φ d μ) := by
  rw [← regularizedMax_zero_eq Q A φ d μ]
  exact smoothedPrimalObjective_convexOn_of_argmax A (convexOn_const 0 convex_univ) hmax

variable [FiniteDimensional ℝ E₁]

private theorem regularizedMax_transpose_eq_flip (A : E₁ →L[ℝ] (E₂ →L[ℝ] ℝ)) (u : E₂) :
    (((ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap).flip u).toContinuousLinearMap =
      A.flip u := by
  ext x
  rfl

variable [FiniteDimensional ℝ E₂]

private theorem regularizedMax_pairingSup_eq_norm (A : E₁ →L[ℝ] (E₂ →L[ℝ] ℝ)) :
    LinearMap.unitSpherePairingSup ((ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap) =
      ‖A‖ :=
  ContinuousLinearMap.sSup_unitSpherePairing_eq_norm A

private theorem regularizedMax_pairing_le (A : E₁ →L[ℝ] (E₂ →L[ℝ] ℝ)) (x : E₁) (u : E₂) :
    A x u ≤ LinearMap.unitSpherePairingSup ((ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap) *
      ‖u‖ * ‖x‖ := by
  rw [regularizedMax_pairingSup_eq_norm]
  calc
    A x u ≤ ‖A.flip u x‖ := le_abs_self _
    _ ≤ ‖A.flip u‖ * ‖x‖ := (A.flip u).le_opNorm x
    _ ≤ ‖A‖ * ‖u‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right (A.norm_flip_apply_le_opNorm u) (norm_nonneg x)

end

open scoped Asymptotics

/-- When the branch attains the smoothed maximum everywhere, the derivative of the
penalized objective evaluated along that branch is the derivative of the maximum. -/
private lemma smoothedMaxFunction_hasFDerivAt_of_formula {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ : ℝ) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    (∀ x,
        HasFDerivAt (fun y => A y (uμ y) - phihat (uμ y) - μ * d2 (uμ y))
          ((A'.flip (uμ x)).toContinuousLinearMap) x) →
    ∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x := by
  classical
  simp only
  intro hformula
  let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
  let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
    (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  intro x
  have hEq :
      fμ = fun y => A y (uμ y) - phihat (uμ y) - μ * d2 (uμ y) := by
    funext y
    exact (smoothedMaxFunction_eq_of_isSmoothedMaximizer Q2 A phihat d2 μ y (uμ y)
      (hmax y)).1
  simpa [fμ, A', hEq] using hformula x

/-- A first-order stationarity condition in the maximizer variable eliminates the derivative
contribution coming from the branch `uμ`. -/
private lemma smoothedMaxFunction_branch_hasFDerivAt_of_stationary {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ) (μ : ℝ) (uμ : E1 → E2) :
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    (∀ x, DifferentiableAt ℝ uμ x) →
    (∀ x,
        HasFDerivAt (fun v => A x v - phihat v - μ * d2 v)
          (0 : E2 →L[ℝ] ℝ) (uμ x)) →
    ∀ x,
      HasFDerivAt (fun y => A y (uμ y) - phihat (uμ y) - μ * d2 (uμ y))
        ((A'.flip (uμ x)).toContinuousLinearMap) x := by
  intro A' huμ hstationary x
  have hmain :
      HasFDerivAt (fun y => A (y - x) (uμ y))
        ((A'.flip (uμ x)).toContinuousLinearMap) x := by
    have hsub : HasFDerivAt (fun y => y - x) (1 : E1 →L[ℝ] E1) x := by
      simpa [sub_eq_add_neg] using! (hasFDerivAt_id x).add_const (-x)
    have hA : HasFDerivAt (fun y => A (y - x)) (A.comp (1 : E1 →L[ℝ] E1)) x := by
      exact A.hasFDerivAt.comp x hsub
    simpa [A', regularizedMax_transpose_eq_flip] using! hA.clm_apply (huμ x).hasFDerivAt
  have hstat :
      HasFDerivAt (fun y => A x (uμ y) - phihat (uμ y) - μ * d2 (uμ y))
        (0 : E1 →L[ℝ] ℝ) x :=
    (hstationary x).comp x (huμ x).hasFDerivAt
  have hsplit :
      (fun y => A y (uμ y) - phihat (uμ y) - μ * d2 (uμ y)) =
        fun y => A (y - x) (uμ y) + (A x (uμ y) - phihat (uμ y) - μ * d2 (uμ y)) := by
    funext y
    rw [show y = (y - x) + x by abel]
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  simpa [hsplit] using! hmain.add hstat

/-- Differentiability of the smoothed max-function from explicit regularity of the selected branch
and first-order stationarity in the maximizer variable. -/
private lemma smoothedMaxFunction_hasFDerivAt_of_stationary {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ) (μ : ℝ)
    (uμ : E1 → E2) (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    (∀ x, DifferentiableAt ℝ uμ x) →
    (∀ x,
        HasFDerivAt (fun v => A x v - phihat v - μ * d2 v)
          (0 : E2 →L[ℝ] ℝ) (uμ x)) →
    ∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x := by
  classical
  simp only
  intro huμ hstationary
  let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
  let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
    (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  have hformula :
      ∀ x,
        HasFDerivAt (fun y => A y (uμ y) - phihat (uμ y) - μ * d2 (uμ y))
          ((A'.flip (uμ x)).toContinuousLinearMap) x := by
    simpa [A'] using
      (smoothedMaxFunction_branch_hasFDerivAt_of_stationary (A := A) (phihat := phihat)
        (d2 := d2) (μ := μ) (uμ := uμ) huμ hstationary)
  simpa [fμ, A'] using
    (smoothedMaxFunction_hasFDerivAt_of_formula (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2)
      (μ := μ) (uμ := uμ) (hmax := hmax) hformula)

set_option maxHeartbeats 400000 in
/-- A quadratic lower bound on the pairing of primal and branch increments gives a
Lipschitz bound of `‖A‖ ^ 2 / (μ * σ2)` for the transposed branch when `μ, σ2 > 0`. -/
private lemma smoothedMaxFunction_fderiv_lipschitz_of_coercivity {E1 E2 : Type*}
    [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (uμ : E1 → E2) (hμ : 0 < μ) (hσ2 : 0 < σ2) :
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    (∀ x1 x2,
        μ * σ2 * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
          (A'.flip (uμ x1 - uμ x2)) (x1 - x2)) →
    ∃ Lμ : ℝ,
      Lμ = (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2 ∧
        LipschitzWith (Real.toNNReal Lμ)
          (fun x => (A'.flip (uμ x)).toContinuousLinearMap) := by
  classical
  simp only
  intro hcoercive
  let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
    (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  let Lμ : ℝ := (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2
  have hμσ_pos : 0 < μ * σ2 := mul_pos hμ hσ2
  have hμσ_nonneg : 0 ≤ μ * σ2 := le_of_lt hμσ_pos
  have hOp_nonneg : 0 ≤ LinearMap.unitSpherePairingSup A' := LinearMap.unitSpherePairingSup_nonneg (A := A')
  have hLμ_nonneg : 0 ≤ Lμ := by
    have hsq : 0 ≤ (LinearMap.unitSpherePairingSup A') ^ 2 := sq_nonneg (LinearMap.unitSpherePairingSup A')
    have hdiv : 0 ≤ 1 / (μ * σ2) := one_div_nonneg.mpr hμσ_nonneg
    exact mul_nonneg hdiv hsq
  refine ⟨Lμ, rfl, LipschitzWith.of_dist_le_mul ?_⟩
  intro x1 x2
  let du : E2 := uμ x1 - uμ x2
  let dx : E1 := x1 - x2
  have hpair_upper :
      (A'.flip du) dx ≤ LinearMap.unitSpherePairingSup A' * ‖du‖ * ‖dx‖ :=
    regularizedMax_pairing_le A dx du
  have hdu_main :
      μ * σ2 * ‖du‖ ^ (2 : ℕ) ≤ LinearMap.unitSpherePairingSup A' * ‖du‖ * ‖dx‖ := by
    exact le_trans (hcoercive x1 x2) hpair_upper
  have hdu_bound :
      μ * σ2 * ‖du‖ ≤ LinearMap.unitSpherePairingSup A' * ‖dx‖ := by
    by_cases hdu_zero : ‖du‖ = 0
    · have hrhs_nonneg : 0 ≤ LinearMap.unitSpherePairingSup A' * ‖dx‖ := mul_nonneg hOp_nonneg (norm_nonneg dx)
      simpa [hdu_zero] using hrhs_nonneg
    · have hdu_ne' : 0 ≠ ‖du‖ := by
        simpa [eq_comm] using hdu_zero
      have hdu_pos : 0 < ‖du‖ := lt_of_le_of_ne (norm_nonneg du) hdu_ne'
      have hmul :
          ‖du‖ * (μ * σ2 * ‖du‖) ≤ ‖du‖ * (LinearMap.unitSpherePairingSup A' * ‖dx‖) := by
        calc
          ‖du‖ * (μ * σ2 * ‖du‖) = μ * σ2 * ‖du‖ ^ (2 : ℕ) := by
            ring_nf
          _ ≤ LinearMap.unitSpherePairingSup A' * ‖du‖ * ‖dx‖ := hdu_main
          _ = ‖du‖ * (LinearMap.unitSpherePairingSup A' * ‖dx‖) := by ring_nf
      nlinarith
  have hu_bound :
      ‖du‖ ≤ (LinearMap.unitSpherePairingSup A' * ‖dx‖) / (μ * σ2) := by
    exact (le_div_iff₀ hμσ_pos).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hdu_bound)
  have hnorm_sub : ‖A.flip (uμ x1) - A.flip (uμ x2)‖ ≤ Lμ * ‖dx‖ := by
    rw [← map_sub]
    calc
      _ ≤ ‖A‖ * ‖du‖ := A.norm_flip_apply_le_opNorm du
      _ = LinearMap.unitSpherePairingSup A' * ‖du‖ := by
        rw [show LinearMap.unitSpherePairingSup A' = ‖A‖ from regularizedMax_pairingSup_eq_norm A]
      _ ≤ LinearMap.unitSpherePairingSup A' *
          ((LinearMap.unitSpherePairingSup A' * ‖dx‖) / (μ * σ2)) :=
        mul_le_mul_of_nonneg_left hu_bound hOp_nonneg
      _ = Lμ * ‖dx‖ := by dsimp [Lμ]; ring
  simpa [A', regularizedMax_transpose_eq_flip, dist_eq_norm, dx,
    Real.toNNReal_of_nonneg hLμ_nonneg] using hnorm_sub

set_option maxHeartbeats 400000 in
/-- For `μ > 0`, a convex penalty and a `σ2`-strongly convex prox term give a
lower bound of `μ * σ2` times the squared distance of the two maximizers for the
pairing of the primal and maximizer differences. -/
private lemma smoothedMaxFunction_key_inequality {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ))
    (phihat d2 : E2 → ℝ) (μ σ2 : ℝ) (hμ : 0 < μ)
    (hconv : StrongConvexOn Q2 σ2 d2) (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ∀ x1 x2,
      μ * σ2 * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
        (A'.flip (uμ x1 - uμ x2)) (x1 - x2) := by
  classical
  intro A'
  have hμ' : 0 ≤ μ := le_of_lt hμ
  rcases hphi with ⟨_, hphiI⟩
  intro x1 x2
  have hu1 : uμ x1 ∈ Q2 := (hmax x1).1
  have hu2 : uμ x2 ∈ Q2 := (hmax x2).1
  let g1 : E2 → ℝ := fun u => phihat u + μ * d2 u - A x1 u
  let g2 : E2 → ℝ := fun u => phihat u + μ * d2 u - A x2 u
  have hsc1 : StrongConvexOn Q2 (μ * σ2) g1 := by
    rcases hconv with ⟨hQ2conv, hconvI⟩
    refine ⟨hQ2conv, ?_⟩
    intro u hu v hv a b ha hb hsum
    have hphiI' : phihat (a • u + b • v) ≤ a * phihat u + b * phihat v := by
      have hphiI'' := hphiI (x := u) hu (y := v) hv (a := a) (b := b) ha hb hsum
      simpa [smul_eq_mul] using hphiI''
    have hsc0 := hconvI (x := u) hu (y := v) hv
    have hsc1 := hsc0 (a := a) (b := b) ha hb hsum
    have hsc2 :
        μ * d2 (a • u + b • v) ≤
          a * μ * d2 u + b * μ * d2 v -
            a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)) := by
      have hmul := mul_le_mul_of_nonneg_left hsc1 hμ'
      -- normalize the scalar factors
      have hmul' :
          μ * (a * d2 u + b * d2 v - a * b * (σ2 / 2 * ‖u - v‖ ^ (2 : ℕ))) =
            a * μ * d2 u + b * μ * d2 v -
              a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)) := by
        ring
      simpa [hmul'] using hmul
    have hsum' :
        phihat (a • u + b • v) + μ * d2 (a • u + b • v) ≤
          a * phihat u + b * phihat v +
            (a * μ * d2 u + b * μ * d2 v -
              a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ))) := by
      exact add_le_add hphiI' hsc2
    have hlin : A x1 (a • u + b • v) = a * A x1 u + b * A x1 v := by
      simp [map_add, map_smul, smul_eq_mul]
    have hlin' : A x1 (a • u + b • v) = a * A x1 u + b * A x1 v := hlin
    calc
      g1 (a • u + b • v)
          = phihat (a • u + b • v) + μ * d2 (a • u + b • v) - A x1 (a • u + b • v) := rfl
      _ ≤
          (a * phihat u + b * phihat v +
            (a * μ * d2 u + b * μ * d2 v -
              a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)))) -
            (a * A x1 u + b * A x1 v) := by
          simpa [hlin'] using (sub_le_sub_right hsum' (A x1 (a • u + b • v)))
      _ = a * g1 u + b * g1 v - a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)) := by
          ring
  have hsc2 : StrongConvexOn Q2 (μ * σ2) g2 := by
    rcases hconv with ⟨hQ2conv, hconvI⟩
    refine ⟨hQ2conv, ?_⟩
    intro u hu v hv a b ha hb hsum
    have hphiI' : phihat (a • u + b • v) ≤ a * phihat u + b * phihat v := by
      have hphiI'' := hphiI (x := u) hu (y := v) hv (a := a) (b := b) ha hb hsum
      simpa [smul_eq_mul] using hphiI''
    have hsc0 := hconvI (x := u) hu (y := v) hv
    have hsc1 := hsc0 (a := a) (b := b) ha hb hsum
    have hsc2 :
        μ * d2 (a • u + b • v) ≤
          a * μ * d2 u + b * μ * d2 v -
            a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)) := by
      have hmul := mul_le_mul_of_nonneg_left hsc1 hμ'
      have hmul' :
          μ * (a * d2 u + b * d2 v - a * b * (σ2 / 2 * ‖u - v‖ ^ (2 : ℕ))) =
            a * μ * d2 u + b * μ * d2 v -
              a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)) := by
        ring
      simpa [hmul'] using hmul
    have hsum' :
        phihat (a • u + b • v) + μ * d2 (a • u + b • v) ≤
          a * phihat u + b * phihat v +
            (a * μ * d2 u + b * μ * d2 v -
              a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ))) := by
      exact add_le_add hphiI' hsc2
    have hlin : A x2 (a • u + b • v) = a * A x2 u + b * A x2 v := by
      simp [map_add, map_smul, smul_eq_mul]
    have hlin' : A x2 (a • u + b • v) = a * A x2 u + b * A x2 v := hlin
    calc
      g2 (a • u + b • v)
          = phihat (a • u + b • v) + μ * d2 (a • u + b • v) - A x2 (a • u + b • v) := rfl
      _ ≤
          (a * phihat u + b * phihat v +
            (a * μ * d2 u + b * μ * d2 v -
              a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)))) -
            (a * A x2 u + b * A x2 v) := by
          simpa [hlin'] using (sub_le_sub_right hsum' (A x2 (a • u + b • v)))
      _ = a * g2 u + b * g2 v - a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)) := by
          ring
  have hmin1 : IsMinOn g1 Q2 (uμ x1) :=
    smoothedPrimalObjectiveArgmax.isMinOn_negatedSlice A
      (hmax x1)
  have hmin2 : IsMinOn g2 Q2 (uμ x2) :=
    smoothedPrimalObjectiveArgmax.isMinOn_negatedSlice A
      (hmax x2)
  have hineq1 :=
    hsc1.quadratic_growth_of_isMinOn_of_mem hu1 hmin1
  have hineq2 :=
    hsc2.quadratic_growth_of_isMinOn_of_mem hu2 hmin2
  have hsum := add_le_add (hineq1 (uμ x2) hu2) (hineq2 (uμ x1) hu1)
  have hnorm : ‖uμ x2 - uμ x1‖ ^ (2 : ℕ) = ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) := by
    simp [norm_sub_rev]
  have hsum' :
      g1 (uμ x1) + g2 (uμ x2) + (μ * σ2) * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
        g1 (uμ x2) + g2 (uμ x1) := by
    have hsum'' :
        g1 (uμ x1) + g2 (uμ x2) +
            (μ * σ2 / 2) * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) +
              (μ * σ2 / 2) * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
          g1 (uμ x2) + g2 (uμ x1) := by
      simpa [hnorm, add_comm, add_left_comm, add_assoc] using hsum
    nlinarith
  have hsum'' :
      μ * σ2 * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
        g1 (uμ x2) + g2 (uμ x1) - g1 (uμ x1) - g2 (uμ x2) := by
    linarith [hsum']
  have hcalc :
      g1 (uμ x2) + g2 (uμ x1) - g1 (uμ x1) - g2 (uμ x2) =
        A x1 (uμ x1) - A x2 (uμ x1) - (A x1 (uμ x2) - A x2 (uμ x2)) := by
    simp [g1, g2, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    ring
  have hfinal :
      μ * σ2 * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
        A x1 (uμ x1) - A x2 (uμ x1) - (A x1 (uμ x2) - A x2 (uμ x2)) := by
    simpa [hcalc] using hsum''
  have hfinal' :
      μ * σ2 * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
        A (x1 - x2) (uμ x1 - uμ x2) := by
    have hrewrite :
        A (x1 - x2) (uμ x1 - uμ x2) =
          A x1 (uμ x1) - A x2 (uμ x1) - (A x1 (uμ x2) - A x2 (uμ x2)) := by
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    rw [hrewrite]
    exact hfinal
  change
      μ * σ2 * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
        A (x1 - x2) (uμ x1 - uμ x2)
  exact hfinal'

set_option maxHeartbeats 5000000 in
/-- A maximizing branch for a convex penalty and a `σ2`-strongly convex prox term
is Lipschitz with constant `‖A‖ / (μ * σ2)` when `μ, σ2 > 0`. -/
private lemma smoothedMaximizer_lipschitz_of_isSmoothedMaximizer {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ∃ Kμ : ℝ,
      Kμ = (LinearMap.unitSpherePairingSup A') / (μ * σ2) ∧
        LipschitzWith (Real.toNNReal Kμ) uμ := by
  classical
  simp only
  let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
    (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  let Kμ : ℝ := (LinearMap.unitSpherePairingSup A') / (μ * σ2)
  have hμσ_pos : 0 < μ * σ2 := mul_pos hμ hσ2
  have hOp_nonneg : 0 ≤ LinearMap.unitSpherePairingSup A' := LinearMap.unitSpherePairingSup_nonneg (A := A')
  have hKμ_nonneg : 0 ≤ Kμ := by
    dsimp [Kμ]
    exact div_nonneg hOp_nonneg (le_of_lt hμσ_pos)
  have hcoercive :
      ∀ x1 x2,
        μ * σ2 * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
          (A'.flip (uμ x1 - uμ x2)) (x1 - x2) := by
    simpa [A'] using
      (smoothedMaxFunction_key_inequality (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2)
        (μ := μ) (σ2 := σ2) (hμ := hμ) (hconv := hconv) (hphi := hphi) (uμ := uμ)
        (hmax := hmax))
  refine ⟨Kμ, rfl, LipschitzWith.of_dist_le_mul ?_⟩
  intro x1 x2
  let du : E2 := uμ x1 - uμ x2
  let dx : E1 := x1 - x2
  have hpair_upper :
      (A'.flip du) dx ≤ LinearMap.unitSpherePairingSup A' * ‖du‖ * ‖dx‖ :=
    regularizedMax_pairing_le A dx du
  have hdu_main :
      μ * σ2 * ‖du‖ ^ (2 : ℕ) ≤ LinearMap.unitSpherePairingSup A' * ‖du‖ * ‖dx‖ := by
    exact le_trans (hcoercive x1 x2) hpair_upper
  have hdu_bound :
      μ * σ2 * ‖du‖ ≤ LinearMap.unitSpherePairingSup A' * ‖dx‖ := by
    by_cases hdu_zero : ‖du‖ = 0
    · have hrhs_nonneg : 0 ≤ LinearMap.unitSpherePairingSup A' * ‖dx‖ := mul_nonneg hOp_nonneg (norm_nonneg dx)
      simpa [hdu_zero] using hrhs_nonneg
    · have hdu_ne' : 0 ≠ ‖du‖ := by
        simpa [eq_comm] using hdu_zero
      have hdu_pos : 0 < ‖du‖ := lt_of_le_of_ne (norm_nonneg du) hdu_ne'
      have hmul :
          ‖du‖ * (μ * σ2 * ‖du‖) ≤ ‖du‖ * (LinearMap.unitSpherePairingSup A' * ‖dx‖) := by
        calc
          ‖du‖ * (μ * σ2 * ‖du‖) = μ * σ2 * ‖du‖ ^ (2 : ℕ) := by
            ring_nf
          _ ≤ LinearMap.unitSpherePairingSup A' * ‖du‖ * ‖dx‖ := hdu_main
          _ = ‖du‖ * (LinearMap.unitSpherePairingSup A' * ‖dx‖) := by ring_nf
      nlinarith
  have hu_bound :
      ‖du‖ ≤ Kμ * ‖dx‖ := by
    dsimp [Kμ]
    have htmp : ‖du‖ * (μ * σ2) ≤ ‖dx‖ * LinearMap.unitSpherePairingSup A' := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hdu_bound
    have htmp' : ‖du‖ ≤ ‖dx‖ * LinearMap.unitSpherePairingSup A' / (μ * σ2) := by
      exact (le_div_iff₀ hμσ_pos).2 htmp
    have hrewrite : ‖dx‖ * LinearMap.unitSpherePairingSup A' / (μ * σ2) = LinearMap.unitSpherePairingSup A' / (μ * σ2) * ‖dx‖ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    exact htmp'.trans_eq hrewrite
  simpa [dist_eq_norm, du, dx, Kμ, Real.toNNReal_of_nonneg hKμ_nonneg, mul_comm, mul_left_comm,
    mul_assoc] using hu_bound

set_option maxHeartbeats 5000000 in
/-- An everywhere-attained smoothed maximum with a Lipschitz maximizer selection
has derivative equal to the transpose of `A` at the selected maximizer. -/
private lemma smoothedMaxFunction_hasFDerivAt_of_lipschitz {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ) (μ : ℝ)
    (uμ : E1 → E2) (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ∀ K : NNReal, LipschitzWith K uμ →
      ∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x := by
  classical
  simp only
  intro K hLip
  let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
  let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
    (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  intro x
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := (K : ℝ) * LinearMap.unitSpherePairingSup A'
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (show 0 ≤ (K : ℝ) by exact_mod_cast K.2)
      (LinearMap.unitSpherePairingSup_nonneg (A := A'))
  have hbigO :
      (fun h : E1 => fμ (x + h) - fμ x -
          ((A'.flip (uμ x)).toContinuousLinearMap) h) =O[nhds (0 : E1)]
        (fun h : E1 => ‖h‖ ^ (2 : ℕ)) := by
    refine Asymptotics.IsBigO.of_bound C <| Filter.Eventually.of_forall ?_
    intro h
    let ux : E2 := uμ x
    let uh : E2 := uμ (x + h)
    have hfx :
        fμ x = A x ux - phihat ux - μ * d2 ux := by
      exact (smoothedMaxFunction_eq_of_isSmoothedMaximizer Q2 A phihat d2 μ x ux (hmax x)).1
    have hfxh :
        fμ (x + h) = A (x + h) uh - phihat uh - μ * d2 uh := by
      exact
        (smoothedMaxFunction_eq_of_isSmoothedMaximizer Q2 A phihat d2 μ (x + h) uh
          (hmax (x + h))).1
    have hux_mem : ux ∈ Q2 := (hmax x).1
    have huh_mem : uh ∈ Q2 := (hmax (x + h)).1
    have hupper_max : A x uh - phihat uh - μ * d2 uh ≤ fμ x := by
      rw [hfx]
      exact isMaxOn_iff.mp (hmax x).2 uh huh_mem
    have hlower_max : A (x + h) ux - phihat ux - μ * d2 ux ≤ fμ (x + h) := by
      rw [hfxh]
      exact isMaxOn_iff.mp (hmax (x + h)).2 ux hux_mem
    have hlower :
        A h ux ≤ fμ (x + h) - fμ x := by
      have hlin : A (x + h) ux = A x ux + A h ux := by
        simp [map_add]
      linarith
    have hupper :
        fμ (x + h) - fμ x ≤ A h uh := by
      have hlin : A (x + h) uh = A x uh + A h uh := by
        simp [map_add]
      linarith
    have herr_nonneg :
        0 ≤ fμ (x + h) - fμ x - ((A'.flip ux).toContinuousLinearMap) h := by
      have hderiv_eval : ((A'.flip ux).toContinuousLinearMap) h = A h ux := by
        rfl
      linarith
    have herr_le :
        fμ (x + h) - fμ x - ((A'.flip ux).toContinuousLinearMap) h ≤ A h (uh - ux) := by
      have hderiv_eval : ((A'.flip ux).toContinuousLinearMap) h = A h ux := by
        rfl
      have hlin : A h uh - A h ux = A h (uh - ux) := by
        simp [uh, ux, sub_eq_add_neg, map_add]
      have hupper' :
          fμ (x + h) - fμ x - A h ux ≤ A h uh - A h ux := by
        linarith
      rw [hderiv_eval]
      exact hupper'.trans_eq hlin
    have hpair_upper :
        A h (uh - ux) ≤ LinearMap.unitSpherePairingSup A' * ‖uh - ux‖ * ‖h‖ :=
      regularizedMax_pairing_le A h (uh - ux)
    have hLip_bound : ‖uh - ux‖ ≤ (K : ℝ) * ‖h‖ := by
      simpa [dist_eq_norm, uh, ux, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        hLip.dist_le_mul (x + h) x
    have hmul :=
      mul_le_mul_of_nonneg_left hLip_bound
        (mul_nonneg (LinearMap.unitSpherePairingSup_nonneg (A := A')) (norm_nonneg h))
    have hquad :
        LinearMap.unitSpherePairingSup A' * ‖uh - ux‖ * ‖h‖ ≤ C * ‖h‖ ^ (2 : ℕ) := by
      calc
        LinearMap.unitSpherePairingSup A' * ‖uh - ux‖ * ‖h‖ =
            (LinearMap.unitSpherePairingSup A' * ‖h‖) * ‖uh - ux‖ := by ring
        _ ≤ (LinearMap.unitSpherePairingSup A' * ‖h‖) * ((K : ℝ) * ‖h‖) := hmul
        _ = C * ‖h‖ ^ (2 : ℕ) := by
            dsimp [C]
            ring
    have herr_abs :
        |fμ (x + h) - fμ x - ((A'.flip ux).toContinuousLinearMap) h| ≤
          C * ‖h‖ ^ (2 : ℕ) := by
      calc
        |fμ (x + h) - fμ x - ((A'.flip ux).toContinuousLinearMap) h|
            = fμ (x + h) - fμ x - ((A'.flip ux).toContinuousLinearMap) h :=
              abs_of_nonneg herr_nonneg
        _ ≤ A h (uh - ux) := herr_le
        _ ≤ LinearMap.unitSpherePairingSup A' * ‖uh - ux‖ * ‖h‖ := hpair_upper
        _ ≤ C * ‖h‖ ^ (2 : ℕ) := hquad
    have hpow_nonneg : 0 ≤ ‖h‖ ^ (2 : ℕ) := by positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hpow_nonneg] using herr_abs
  exact hbigO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

/-- For a convex penalty and a strongly convex prox term of positive modulus scaled
by `μ > 0`, the derivative of the smoothed maximum at every point is the transpose
of `A` applied to a feasible maximizer at that point. -/
lemma smoothedMaxFunction_hasFDerivAt_of_isSmoothedMaximizer {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x := by
  simp only
  intro x
  have hzero : DifferentiableAt ℝ (0 : E1 → ℝ) x := differentiableAt_const (c := 0)
  have h := smoothedPrimalObjective_hasFDerivAt_of_argmax A hphi hconv hμ hσ2 hmax hzero
  simpa only [regularizedMax_zero_eq, regularizedMax_transpose_eq_flip,
    fderiv_zero, Pi.zero_apply, zero_add] using h

/-- The derivative of the smoothed maximum at `x` sends `h` to `A h (uμ x)`, where
`uμ x` is the selected maximizer. The penalty is convex and the scaled prox term
has positive strong convexity modulus. -/
lemma smoothedMaxFunction_hasFDerivAt {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) :
    let uμ : E1 → E2 :=
      smoothedMaximizer Q2 A phihat d2 μ hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x := by
  classical
  let uμ : E1 → E2 :=
    smoothedMaximizer Q2 A phihat d2 μ hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2
  have hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x := by
    simpa [uμ] using
      (smoothedMaximizer_isSmoothedMaximizer (Q2 := Q2) (A := A) (phihat := phihat)
        (d2 := d2) (μ := μ) hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2)
  simpa [uμ] using
    (smoothedMaxFunction_hasFDerivAt_of_isSmoothedMaximizer (Q2 := Q2) (A := A)
      (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2) (hμ := hμ) (hσ2 := hσ2)
      (hconv := hconv) (hphi := hphi) (uμ := uμ) (hmax := hmax))

/-- For a convex penalty and positively scaled strongly convex prox term of positive
modulus, the Fréchet derivative is the transpose of `A` evaluated at the maximizing branch. -/
lemma smoothedMaxFunction_fderiv_of_isSmoothedMaximizer {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ∀ x, fderiv ℝ fμ x = ((A'.flip (uμ x)).toContinuousLinearMap) := by
  classical
  simp only
  intro x
  exact (smoothedMaxFunction_hasFDerivAt_of_isSmoothedMaximizer
    (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
    (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi) (uμ := uμ)
    (hmax := hmax) x).fderiv

/-- With a convex penalty and a positively scaled prox term of positive strong
convexity modulus, the Fréchet derivative is the transpose of `A` at the selected maximizer. -/
lemma smoothedMaxFunction_fderiv {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) :
    let uμ : E1 → E2 :=
      smoothedMaximizer Q2 A phihat d2 μ hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ∀ x, fderiv ℝ fμ x = ((A'.flip (uμ x)).toContinuousLinearMap) := by
  classical
  simp only
  intro x
  exact (smoothedMaxFunction_hasFDerivAt
    (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
    (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi) (hQ2_closed := hQ2_closed)
    (hQ2_bdd := hQ2_bdd) (hQ2_nonempty := hQ2_nonempty) (hphihat := hphihat) (hd2 := hd2)
    x).fderiv

/-- For a convex penalty, a `σ2`-strongly convex prox term and `μ, σ2 > 0`, the
transpose field of a maximizing branch is Lipschitz with constant `‖A‖ ^ 2 / (μ * σ2)`. -/
lemma smoothedMaxFunction_fderiv_lipschitz_of_isSmoothedMaximizer {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ∃ Lμ : ℝ,
      Lμ = (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2 ∧
        LipschitzWith (Real.toNNReal Lμ)
          (fun x => (A'.flip (uμ x)).toContinuousLinearMap) := by
  classical
  simp only
  let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
    (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  have hcoercive :
      ∀ x1 x2,
        μ * σ2 * ‖uμ x1 - uμ x2‖ ^ (2 : ℕ) ≤
          (A'.flip (uμ x1 - uμ x2)) (x1 - x2) := by
    simpa [A'] using
      (smoothedMaxFunction_key_inequality (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2)
        (μ := μ) (σ2 := σ2) (hμ := hμ) (hconv := hconv) (hphi := hphi) (uμ := uμ)
        (hmax := hmax))
  simpa [A'] using
    (smoothedMaxFunction_fderiv_lipschitz_of_coercivity (Q2 := Q2) (A := A)
      (phihat := phihat)
      (d2 := d2) (μ := μ) (σ2 := σ2) (uμ := uμ) (hμ := hμ) (hσ2 := hσ2) hcoercive)

/-- The transpose field of the selected maximizer is Lipschitz with constant
`‖A‖ ^ 2 / (μ * σ2)` for a convex penalty, a `σ2`-strongly convex prox term
and positive `μ` and `σ2`. -/
lemma smoothedMaxFunction_fderiv_lipschitz {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) :
    let uμ : E1 → E2 :=
      smoothedMaximizer Q2 A phihat d2 μ hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ∃ Lμ : ℝ,
      Lμ = (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2 ∧
        LipschitzWith (Real.toNNReal Lμ)
          (fun x => (A'.flip (uμ x)).toContinuousLinearMap) := by
  classical
  simp only
  exact smoothedMaxFunction_fderiv_lipschitz_of_isSmoothedMaximizer
    (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
    (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi)
    (uμ := smoothedMaximizer Q2 A phihat d2 μ hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2)
    (hmax := smoothedMaximizer_isSmoothedMaximizer (Q2 := Q2) (A := A) (phihat := phihat)
      (d2 := d2) (μ := μ) hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2)

/-- If the attained branch objective has the transpose derivative formula, the
smoothed maximum is convex and continuously differentiable with that derivative.
A convex penalty and a positively scaled strongly convex prox term of positive
modulus give the Lipschitz bound `‖A‖ ^ 2 / (μ * σ2)`. -/
private theorem smoothedMaxFunction_properties_of_formula {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ))
    (phihat d2 : E2 → ℝ) (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2)
    (hconv : StrongConvexOn Q2 σ2 d2) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ConvexOn ℝ Q2 phihat →
    (∀ x,
        HasFDerivAt (fun y => A y (uμ y) - phihat (uμ y) - μ * d2 (uμ y))
          ((A'.flip (uμ x)).toContinuousLinearMap) x) →
    ContDiff ℝ (1 : ℕ∞) fμ ∧
      ConvexOn ℝ Set.univ fμ ∧
      (∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x) ∧
      ∃ Lμ : ℝ,
        Lμ = (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2 ∧
          LipschitzWith (Real.toNNReal Lμ)
            (fun x => (A'.flip (uμ x)).toContinuousLinearMap) := by
  classical
  simp only
  intro hphi hformula
  let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
  let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
    (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  have hconvex : ConvexOn ℝ Set.univ fμ := by
    simpa [fμ] using (regularizedMax_zero_convex Q2 A phihat d2 μ uμ hmax)
  have hderiv :
      ∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x := by
    simpa [fμ, A'] using
      (smoothedMaxFunction_hasFDerivAt_of_formula (Q2 := Q2) (A := A) (phihat := phihat)
        (d2 := d2)
        (μ := μ) (uμ := uμ) (hmax := hmax) hformula)
  have hLipschitz :
      ∃ Lμ : ℝ,
        Lμ = (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2 ∧
          LipschitzWith (Real.toNNReal Lμ)
            (fun x => (A'.flip (uμ x)).toContinuousLinearMap) := by
    simpa [A'] using
      (smoothedMaxFunction_fderiv_lipschitz_of_isSmoothedMaximizer
        (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
        (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi) (uμ := uμ)
        (hmax := hmax))
  have hdiff : Differentiable ℝ fμ := by
    intro x
    exact (hderiv x).differentiableAt
  have hfderiv :
      fderiv ℝ fμ = fun x => (A'.flip (uμ x)).toContinuousLinearMap := by
    funext x
    exact (hderiv x).fderiv
  rcases hLipschitz with ⟨Lμ, hLμ, hLip⟩
  have hcont_fderiv : Continuous (fderiv ℝ fμ) := by
    simpa [hfderiv] using hLip.continuous
  have hContDiff : ContDiff ℝ (1 : ℕ∞) fμ := by
    exact (contDiff_one_iff_fderiv).2 ⟨hdiff, hcont_fderiv⟩
  exact ⟨hContDiff, hconvex, hderiv, ⟨Lμ, hLμ, hLip⟩⟩

/-- A differentiable maximizing branch stationary in the maximizer variable gives
the transpose derivative formula and continuous differentiability of the convex
smoothed maximum. With a convex penalty and a positively scaled strongly convex prox
term of positive modulus, the derivative has Lipschitz bound `‖A‖ ^ 2 / (μ * σ2)`. -/
private theorem smoothedMaxFunction_properties_of_stationary {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    (∀ x, DifferentiableAt ℝ uμ x) →
    (∀ x,
        HasFDerivAt (fun v => A x v - phihat v - μ * d2 v)
          (0 : E2 →L[ℝ] ℝ) (uμ x)) →
    ContDiff ℝ (1 : ℕ∞) fμ ∧
      ConvexOn ℝ Set.univ fμ ∧
      (∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x) ∧
      ∃ Lμ : ℝ,
        Lμ = (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2 ∧
          LipschitzWith (Real.toNNReal Lμ)
            (fun x => (A'.flip (uμ x)).toContinuousLinearMap) := by
  classical
  simp only
  intro huμ hstationary
  let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
    (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  have hformula :
      ∀ x,
        HasFDerivAt (fun y => A y (uμ y) - phihat (uμ y) - μ * d2 (uμ y))
          ((A'.flip (uμ x)).toContinuousLinearMap) x := by
    simpa [A'] using
      (smoothedMaxFunction_branch_hasFDerivAt_of_stationary (A := A) (phihat := phihat)
        (d2 := d2) (μ := μ) (uμ := uμ) huμ hstationary)
  exact smoothedMaxFunction_properties_of_formula
    (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
    (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (uμ := uμ) (hmax := hmax)
    hphi hformula

/-- An everywhere-attained smoothed maximum with convex penalty and a
`σ2`-strongly convex prox term is convex and continuously differentiable for
`μ, σ2 > 0`. Its derivative is the transpose evaluated at the maximizing branch,
with Lipschitz bound `‖A‖ ^ 2 / (μ * σ2)`. -/
private theorem smoothedMaxFunction_properties_of_isSmoothedMaximizer {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ContDiff ℝ (1 : ℕ∞) fμ ∧
      ConvexOn ℝ Set.univ fμ ∧
      (∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x) ∧
      ∃ Lμ : ℝ,
        Lμ = (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2 ∧
          LipschitzWith (Real.toNNReal Lμ)
            (fun x => (A'.flip (uμ x)).toContinuousLinearMap) := by
  classical
  simp only
  let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
  let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
    (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  have hconvex : ConvexOn ℝ Set.univ fμ := by
    simpa [fμ] using (regularizedMax_zero_convex Q2 A phihat d2 μ uμ hmax)
  have hderiv : ∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x :=
    smoothedMaxFunction_hasFDerivAt_of_isSmoothedMaximizer Q2 A phihat d2 μ σ2
      hμ hσ2 hconv hphi uμ hmax
  have hdiff : Differentiable ℝ fμ := by
    intro x
    exact (hderiv x).differentiableAt
  have hfderiv :
      fderiv ℝ fμ = fun x => (A'.flip (uμ x)).toContinuousLinearMap := by
    funext x
    exact (hderiv x).fderiv
  rcases
      (by
        simpa [A'] using
          (smoothedMaxFunction_fderiv_lipschitz_of_isSmoothedMaximizer
            (Q2 := Q2) (A := A) (phihat := phihat)
            (d2 := d2) (μ := μ) (σ2 := σ2) (hμ := hμ) (hσ2 := hσ2) (hconv := hconv)
            (hphi := hphi) (uμ := uμ) (hmax := hmax)) :
        ∃ Lμ : ℝ,
          Lμ = (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2 ∧
            LipschitzWith (Real.toNNReal Lμ)
              (fun x => (A'.flip (uμ x)).toContinuousLinearMap))
    with ⟨Lμ, hLμ, hLip⟩
  have hcont_fderiv : Continuous (fderiv ℝ fμ) := by
    simpa [hfderiv] using hLip.continuous
  have hContDiff : ContDiff ℝ (1 : ℕ∞) fμ := by
    exact (contDiff_one_iff_fderiv).2 ⟨hdiff, hcont_fderiv⟩
  exact ⟨hContDiff, hconvex, hderiv, ⟨Lμ, hLμ, hLip⟩⟩

/-- For a convex penalty and a `σ2`-strongly convex prox term with `μ, σ2 > 0`,
the smoothed maximum is convex and continuously differentiable. Its derivative
is the transpose of `A` at the maximizer selected on the closed, bounded, nonempty
feasible set, and is Lipschitz with constant `‖A‖ ^ 2 / (μ * σ2)`. -/
theorem smoothedMaxFunction_properties {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) :
    let uμ : E1 → E2 :=
      smoothedMaximizer Q2 A phihat d2 μ hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    ContDiff ℝ (1 : ℕ∞) fμ ∧
      ConvexOn ℝ Set.univ fμ ∧
      (∀ x, HasFDerivAt fμ ((A'.flip (uμ x)).toContinuousLinearMap) x) ∧
      ∃ Lμ : ℝ,
        Lμ = (1 / (μ * σ2)) * (LinearMap.unitSpherePairingSup A') ^ 2 ∧
          LipschitzWith (Real.toNNReal Lμ)
            (fun x => (A'.flip (uμ x)).toContinuousLinearMap) := by
  classical
  simp only
  exact smoothedMaxFunction_properties_of_isSmoothedMaximizer
    (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
    (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi)
    (uμ := smoothedMaximizer Q2 A phihat d2 μ hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2)
    (hmax := smoothedMaximizer_isSmoothedMaximizer (Q2 := Q2) (A := A) (phihat := phihat)
      (d2 := d2) (μ := μ) hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2)

/-- Continuous differentiability of the smoothed max-function along an abstract maximizing branch. -/
private theorem smoothedMaxFunction_contDiff_of_isSmoothedMaximizer {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    ContDiff ℝ (1 : ℕ∞) fμ := by
  classical
  simp only
  rcases smoothedMaxFunction_properties_of_isSmoothedMaximizer
      (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
      (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi) (uμ := uμ)
      (hmax := hmax) with ⟨hContDiff, _, _, _⟩
  exact hContDiff

/-- Canonical continuous differentiability theorem for the smoothed max-function, using
`u_μ := smoothedMaximizer ...`. -/
theorem smoothedMaxFunction_contDiff {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    ContDiff ℝ (1 : ℕ∞) fμ := by
  classical
  simp only
  rcases smoothedMaxFunction_properties
      (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
      (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi) (hQ2_closed := hQ2_closed)
      (hQ2_bdd := hQ2_bdd) (hQ2_nonempty := hQ2_nonempty) (hphihat := hphihat) (hd2 := hd2)
    with ⟨hContDiff, _, _, _⟩
  exact hContDiff

/-- Differentiability of the smoothed max-function along an abstract maximizing branch. -/
theorem smoothedMaxFunction_differentiable_of_isSmoothedMaximizer {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    Differentiable ℝ fμ := by
  classical
  simp only
  exact
    (smoothedMaxFunction_contDiff_of_isSmoothedMaximizer
      (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
      (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi) (uμ := uμ)
      (hmax := hmax)).differentiable (by decide)

/-- Canonical differentiability theorem for the smoothed max-function, using
`u_μ := smoothedMaximizer ...`. -/
theorem smoothedMaxFunction_differentiable {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    Differentiable ℝ fμ := by
  classical
  simp only
  have hContDiff :
      ContDiff ℝ (1 : ℕ∞) (SmoothedMaxFunction Q2 A phihat d2 μ) := by
    simpa using
      (smoothedMaxFunction_contDiff
        (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
        (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi)
        (hQ2_closed := hQ2_closed) (hQ2_bdd := hQ2_bdd) (hQ2_nonempty := hQ2_nonempty)
        (hphihat := hphihat) (hd2 := hd2))
  exact hContDiff.differentiable (by decide)

/-- Convexity of the smoothed max-function along an abstract maximizing branch. -/
theorem smoothedMaxFunction_convex_of_isSmoothedMaximizer {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (uμ : E1 → E2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    ConvexOn ℝ Set.univ fμ := by
  exact regularizedMax_zero_convex Q2 A phihat d2 μ uμ hmax

/-- Canonical convexity theorem for the smoothed max-function, using
`u_μ := smoothedMaximizer ...`. -/
theorem smoothedMaxFunction_convex {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ)
    (μ σ2 : ℝ) (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hphi : ConvexOn ℝ Q2 phihat) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) :
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    ConvexOn ℝ Set.univ fμ := by
  classical
  simp only
  rcases smoothedMaxFunction_properties
      (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ) (σ2 := σ2)
      (hμ := hμ) (hσ2 := hσ2) (hconv := hconv) (hphi := hphi) (hQ2_closed := hQ2_closed)
      (hQ2_bdd := hQ2_bdd) (hQ2_nonempty := hQ2_nonempty) (hphihat := hphihat) (hd2 := hd2)
    with ⟨_, hconvex, _, _⟩
  exact hconvex
