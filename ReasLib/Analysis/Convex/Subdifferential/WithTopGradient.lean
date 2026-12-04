/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Analysis.Convex.ClosedWithTopFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.Convex.FirstOrder
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Gradients and subdifferentials for functions with positive infinity

At an interior point of the effective domain, if the finite real part is
convex and differentiable, the subdifferential is the singleton containing
its gradient. The gradient supplies an affine lower support, and the
support inequalities in opposite directions give uniqueness.

If the finite real part is `C²` on the interior, an interior maximizer of
`y ↦ ⟪s, y⟫ - f(y)` over the effective domain has gradient `s`. For a
closed convex function, an interior point with gradient `s` also gives
such a maximizer.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapters 3 and 5.
-/

public section

open scoped Gradient Topology WithTopConvexAnalysis
open Filter

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Convexity of the finite real part of a `WithTop ℝ`-valued function implies that its gradient
at an interior point of the effective domain gives an affine lower support throughout that domain. -/
lemma gradient_support_inequality_of_hasGradientAt
    {f : E → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) {x : E}
    (hx : x ∈ interior (dom f)) {g : E}
    (hgrad : HasGradientAt (withTopRealPart f) g x) :
    ∀ ⦃y : E⦄, y ∈ dom f →
      withTopRealPart f y ≥ withTopRealPart f x + inner ℝ g (y - x) := by
  intro y hy
  -- The Fréchet supporting inequality comes from convexity on the segment from `x` to `y`.
  simpa only [InnerProductSpace.toDual_apply_apply] using
    hf.firstOrder_of_hasFDerivAt hgrad.hasFDerivAt (interior_subset hx) hy

namespace WithTopConvexAnalysis

/-- If the finite real part is convex on the effective domain, its gradient at an interior point
belongs to the subdifferential there because its affine support inequality holds on that domain. -/
lemma gradient_mem_subdifferential_of_hasGradientAt
    {f : E → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) {x : E}
    (hx : x ∈ interior (dom f)) {g : E}
    (hgrad : HasGradientAt (withTopRealPart f) g x) :
    g ∈ ∂ f(x) := by
  -- Convert the real supporting inequality into the owner-level `WithTop` subgradient condition.
  refine mem_subdifferential_iff.mpr ?_
  constructor
  · exact interior_subset hx
  · intro y hy
    have hsupport :=
      gradient_support_inequality_of_hasGradientAt hf hx hgrad hy
    rw [← coe_withTopRealPart hy, ← coe_withTopRealPart (interior_subset hx)]
    exact_mod_cast hsupport

/-- At an interior point of the effective domain, the inner product of any subgradient with a
direction is at most the inner product of the gradient of the finite real part with that direction. -/
private lemma inner_le_inner_gradient_of_mem_subdifferential_of_hasGradientAt
    {f : E → WithTop ℝ} {x g h : E}
    (hx : x ∈ interior (dom f))
    (hgrad : HasGradientAt (withTopRealPart f) g x)
    (hh : h ∈ ∂ f(x)) :
    ∀ p : E, inner ℝ h p ≤ inner ℝ g p := by
  intro p
  have hx_dom : x ∈ dom f := interior_subset hx
  have hhsub := mem_subdifferential_iff.mp hh
  have hline_grad : HasLineDerivAt ℝ (withTopRealPart f) (inner ℝ g p) x p := by
    -- Read the Fréchet gradient as the derivative of the one-dimensional slice in direction `p`.
    simpa only [InnerProductSpace.toDual_apply_apply] using hgrad.hasFDerivAt.hasLineDerivAt p
  have hpath : Tendsto (fun α : ℝ ↦ x + α • p) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ x + α • p) (0 : ℝ) := by
      fun_prop
    simpa only [zero_smul, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hdom : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f := by
    -- Interior points keep the whole ray inside the effective domain for small positive times.
    exact hpath.eventually (mem_interior_iff_mem_nhds.mp hx)
  have hlim :
      Tendsto (fun α : ℝ ↦ (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
        (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ g p)) := by
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
      hline_grad.tendsto_slope_zero_right
  have hineq :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        inner ℝ h p ≤ (withTopRealPart f (x + α • p) - withTopRealPart f x) / α := by
    filter_upwards [hdom, self_mem_nhdsWithin] with α hαdom hαpos
    have hsubineq :
        f (x + α • p) ≥ f x + (inner ℝ h (x + α • p - x) : WithTop ℝ) :=
      hhsub.2 hαdom
    have hreal :
        withTopRealPart f (x + α • p) ≥ withTopRealPart f x + α * inner ℝ h p := by
      rw [← coe_withTopRealPart hαdom, ← coe_withTopRealPart hx_dom] at hsubineq
      have hinner : inner ℝ h (x + α • p - x) = α * inner ℝ h p := by
        simp [inner_smul_right]
      rw [hinner] at hsubineq
      exact_mod_cast hsubineq
    have hdiff : α * inner ℝ h p ≤ withTopRealPart f (x + α • p) - withTopRealPart f x := by
      linarith
    exact (le_div_iff₀ hαpos).2 (by simpa [mul_comm] using hdiff)
  exact tendsto_le_of_eventuallyLE tendsto_const_nhds hlim hineq

/-- At an interior point of the effective domain, every subgradient equals the gradient of the
finite real part whenever that gradient exists. The supporting inequalities in opposite
directions force the two vectors to have equal inner products with every direction. -/
lemma eq_gradient_of_mem_subdifferential_of_hasGradientAt
    {f : E → WithTop ℝ} {x g h : E}
    (hx : x ∈ interior (dom f))
    (hgrad : HasGradientAt (withTopRealPart f) g x)
    (hh : h ∈ ∂ f(x)) :
    h = g := by
  -- Equality of all inner products forces equality in the ambient real inner-product space.
  apply ext_inner_right ℝ
  intro p
  have hpos :
      inner ℝ h p ≤ inner ℝ g p :=
    inner_le_inner_gradient_of_mem_subdifferential_of_hasGradientAt hx hgrad hh p
  have hneg : inner ℝ h p ≥ inner ℝ g p := by
    -- Apply the same one-sided comparison to `-p` and use linearity of the inner product.
    have hneg' :
        inner ℝ h (-p) ≤ inner ℝ g (-p) :=
      inner_le_inner_gradient_of_mem_subdifferential_of_hasGradientAt hx hgrad hh (-p)
    simpa only [inner_neg_right, neg_le_neg_iff] using hneg'
  exact le_antisymm hpos hneg

end WithTopConvexAnalysis

/-- If the finite real part of a `WithTop ℝ`-valued function on a complete real inner-product
space is convex on its effective domain and has gradient `g` at an interior point, its
subdifferential there is the singleton `{g}`. -/
-- Proof sketch: convexity and the explicit gradient witness at `x` give the supporting-plane
-- inequality with slope `g`, so `g` lies in the subdifferential. For the reverse inclusion,
-- compare the subgradient inequality for an arbitrary `h ∈ ∂f(x)` along directions `p` and `-p`;
-- differentiability identifies the corresponding directional increments with the same linear
-- functional `p ↦ ⟪g, p⟫`, forcing `h = g`.
theorem subdifferential_eq_singleton_of_hasGradientAt
    {f : E → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) {x : E}
    (hx : x ∈ interior (dom f)) {g : E}
    (hgrad : HasGradientAt (withTopRealPart f) g x) :
    ∂ f(x) = {g} := by
  -- First show that the displayed gradient is a subgradient, then prove every subgradient
  -- coincides with it.
  apply Set.ext
  intro h
  constructor
  · intro hh
    have hEq : h = g :=
      WithTopConvexAnalysis.eq_gradient_of_mem_subdifferential_of_hasGradientAt hx hgrad hh
    simp [hEq]
  · intro hh
    rcases Set.mem_singleton_iff.mp hh with rfl
    exact WithTopConvexAnalysis.gradient_mem_subdifferential_of_hasGradientAt hf hx hgrad

/-- If the finite real part of a `WithTop ℝ`-valued function on a complete real inner-product
space is convex on its effective domain and differentiable at an interior point, its
subdifferential there is the singleton containing the gradient of the finite real part. -/
-- Proof sketch: convexity and differentiability at `x` give the supporting-plane inequality with
-- slope `∇ (withTopRealPart f) x`, so the gradient lies in the subdifferential. For the reverse
-- inclusion, compare the subgradient inequality for an arbitrary `g ∈ ∂f(x)` along directions
-- `p` and `-p`; differentiability identifies the directional derivatives with pairings against
-- `∇ (withTopRealPart f) x`, forcing `g = ∇ (withTopRealPart f) x`.
theorem subdifferential_eq_singleton_gradient
    {f : E → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) {x : E}
    (hx : x ∈ interior (dom f))
    (hfd : DifferentiableAt ℝ (withTopRealPart f) x) :
    ∂ f(x) = {∇ (withTopRealPart f) x} := by
  exact subdifferential_eq_singleton_of_hasGradientAt hf hx hfd.hasGradientAt

end

section FenchelSupport

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → WithTop ℝ}

/-- At an interior Fenchel-support maximizer for a primal function whose real part
is `C²` on the interior, the primal gradient equals the dual slope. -/
lemma gradient_eq_of_fenchelSupport_isMaxOn_interior
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    {s x : E}
    (hx : x ∈ interior (dom f))
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x) :
    ∇ (withTopRealPart f) x = s := by
  let φ : E → ℝ := fun y ↦ inner ℝ s y - withTopRealPart f y
  have hdom_nhds : dom f ∈ nhds x := by
    exact Filter.mem_of_superset (IsOpen.mem_nhds isOpen_interior hx) interior_subset
  have hlocalMax : IsLocalMax φ x := by
    -- Global maximality on `dom f` becomes local maximality because `x` is interior to `dom f`.
    simpa [φ] using hmax.isLocalMax hdom_nhds
  have hcontDiffAt :
      ContDiffAt ℝ 1 (withTopRealPart f) x := by
    -- Restrict the `C²` hypothesis to the interior point `x`.
    exact (hf_contDiff.of_le (by norm_num)).contDiffAt (IsOpen.mem_nhds isOpen_interior hx)
  have hdiff :
      DifferentiableAt ℝ (withTopRealPart f) x := by
    -- The `C²` hypothesis gives differentiability of the primal finite real part at interior
    -- points.
    exact hcontDiffAt.differentiableAt (by norm_num)
  have hlin :
      HasFDerivAt (fun y : E ↦ inner ℝ s y) (innerSL ℝ s) x := by
    -- The support functional is linear, so its derivative is the same linear map everywhere.
    simpa using (innerSL ℝ s).hasFDerivAt
  have hφ :
      HasFDerivAt φ ((innerSL ℝ s) - fderiv ℝ (withTopRealPart f) x) x := by
    -- Differentiate the support functional minus the primal finite real part.
    exact hlin.fun_sub hdiff.hasFDerivAt
  have hfrechet_zero :
      (innerSL ℝ s) - fderiv ℝ (withTopRealPart f) x = 0 :=
    hlocalMax.hasFDerivAt_eq_zero hφ
  have hs_eq_grad : s = ∇ (withTopRealPart f) x := by
    -- Equality of the Fréchet derivatives gives equality of all inner products against test
    -- vectors, hence equality of the representing vectors.
    apply ext_inner_right ℝ
    intro y
    have hzero_apply :
        ((innerSL ℝ s) - fderiv ℝ (withTopRealPart f) x) y = 0 := by
      exact congrArg (fun L : StrongDual ℝ E ↦ L y) hfrechet_zero
    change inner ℝ s y - fderiv ℝ (withTopRealPart f) x y = 0 at hzero_apply
    rw [hdiff.hasGradientAt.fderiv_apply] at hzero_apply
    exact sub_eq_zero.mp hzero_apply
  exact hs_eq_grad.symm

/-- For a closed convex primal function whose real part is `C²` on the interior,
an interior point maximizes the Fenchel support functional at its gradient slope. -/
lemma fenchelSupport_isMaxOn_of_gradient_eq_interior
    (hf_closedConvex : ClosedConvexFunction f)
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    {t y : E}
    (hy : y ∈ interior (dom f))
    (hgrad : ∇ (withTopRealPart f) y = t) :
    IsMaxOn (fun z : E ↦ inner ℝ t z - withTopRealPart f z) (dom f) y := by
  have hgradAt :
      HasGradientAt (withTopRealPart f) (∇ (withTopRealPart f) y) y := by
    -- Restrict the `C²` regularity to the interior point `y` to obtain the gradient witness.
    exact
      (((hf_contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (IsOpen.mem_nhds isOpen_interior hy)).differentiableAt (by norm_num)).hasGradientAt
  have hgradAt' : HasGradientAt (withTopRealPart f) t y := hgrad ▸ hgradAt
  intro z hz
  have hminorant := gradient_support_inequality_of_hasGradientAt
    hf_closedConvex.convexOn_withTopRealPart hy hgradAt' hz
  rw [inner_sub_right] at hminorant
  change inner ℝ t z - withTopRealPart f z ≤ inner ℝ t y - withTopRealPart f y
  linarith

end FenchelSupport
