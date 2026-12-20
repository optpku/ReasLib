/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import ReasLib.Analysis.Convex.FirstOrder
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Regularity from subgradients of extended-real convex functions

A constrained subgradient gives a continuous affine minorant touching the real
representative at its base point. Nonempty constrained subdifferentials throughout
a set imply lower semicontinuity there and also imply convexity when the set is convex.

Subgradient norm bounds control differences of finite function values. The module
derives Lipschitz estimates from uniformly bounded choices of subgradients and
from affine growth bounds on a ball.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
-/

public section

open scoped Topology WithTopConvexAnalysis

universe u

section Constrained

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `f` is finite on `Q`, a constrained subgradient at `x` gives a continuous affine
minorant that agrees with the real representative at `x`. Consequently, the real representative
is lower semicontinuous at `x` within `Q`. -/
theorem lowerSemicontinuousWithinAt_of_constrainedSubgradient
    {Q : Set E} {f : E → WithTop ℝ} {x g : E}
    (hfin : Q ⊆ dom f) (hg : g ∈ ∂[Q] f(x)) :
    LowerSemicontinuousWithinAt (withTopRealPart f) Q x := by
  rw [lowerSemicontinuousWithinAt_iff]
  intro y hy
  let affine : E → ℝ := fun z ↦ withTopRealPart f x + inner ℝ g (z - x)
  have hcont : Continuous affine :=
    continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))
  have hbase : y < affine x := by
    simpa [affine] using hy
  have heventually : ∀ᶠ z in 𝓝[Q] x, y < affine z :=
    lowerSemicontinuousWithinAt_iff.mp hcont.continuousWithinAt.lowerSemicontinuousWithinAt
      y hbase
  filter_upwards [self_mem_nhdsWithin, heventually] with z hzQ hz
  exact lt_of_lt_of_le hz
    (withTopRealPart_le_of_mem_constrainedSubdifferential Q f hg hzQ (hfin hzQ))

variable (Q : Set E) (f : E → WithTop ℝ)

/-- If the constrained subdifferential is nonempty everywhere on `Q`, a constrained subgradient
at `x ∈ Q` gives a continuous affine minorant touching the real representative at `x`. Thus
each strict lower bound at `x` persists near `x` within `Q`. -/
lemma lowerSemicontinuousWithinAt_of_mem_constrainedSubdifferential
    (hsub : ∀ x ∈ Q, (∂[Q] f(x)).Nonempty) {x g : E} (_hxQ : x ∈ Q) (hg : g ∈ ∂[Q] f(x)) :
    LowerSemicontinuousWithinAt (withTopRealPart f) Q x :=
  lowerSemicontinuousWithinAt_of_constrainedSubgradient
    (fun _ hy ↦ mem_dom_of_constrainedSubdifferential_nonempty Q f hsub hy) hg

/-- If `Q` is convex and the constrained subdifferential is nonempty at each point of `Q`,
then `f` is finite on `Q` and its real representative is convex there. The supporting linear
terms cancel in the weighted sum of the bounds at the endpoints of a segment. -/
theorem convexOn_of_constrainedSubdifferential_nonempty
    (hQ_convex : Convex ℝ Q)
    (hsub : ∀ x ∈ Q, (∂[Q] f(x)).Nonempty) :
    ConvexOn ℝ Q (withTopRealPart f) := by
  classical
  have hex (x : E) : ∃ g : E, x ∈ Q → g ∈ ∂[Q] f(x) := by
    by_cases hx : x ∈ Q
    · obtain ⟨g, hg⟩ := hsub x hx
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨0, fun hx' ↦ (hx hx').elim⟩
  choose g hg using hex
  refine convexOn_of_forall_linear_support (g := fun x ↦ innerₗ E (g x)) hQ_convex ?_
  intro x hx y hy
  simpa only [innerₗ_apply_apply] using
    withTopRealPart_le_of_mem_constrainedSubdifferential Q f (hg x hx) hy
      (mem_dom_of_constrainedSubdifferential_nonempty Q f hsub hy)

/-- Nonempty constrained subdifferentials on `Q` imply finiteness and lower semicontinuity of
the real representative on `Q`. At each point the subgradient supplies a continuous affine
minorant, so this holds for arbitrary feasible sets. -/
theorem lowerSemicontinuousOn_of_constrainedSubdifferential_nonempty
    (hsub : ∀ x ∈ Q, (∂[Q] f(x)).Nonempty) :
    LowerSemicontinuousOn (withTopRealPart f) Q := by
  rw [lowerSemicontinuousOn_iff]
  intro x hxQ
  obtain ⟨g, hg⟩ := hsub x hxQ
  exact lowerSemicontinuousWithinAt_of_mem_constrainedSubdifferential Q f hsub hxQ hg

end Constrained

namespace WithTopConvexAnalysis

section Constrained

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Suppose the effective domain of the proper function `f` lies in the convex set `Q₁`.
If the constrained subdifferential is nonempty at every point of `Q₁`, then the real
representative of `f` is convex and lower semicontinuous on `Q₁`. -/
theorem convexOn_lsc_of_nonempty
    {Q₁ : Set E} {f : E → WithTop ℝ}
    (hQ₁_convex : Convex ℝ Q₁)
    (_hdom : dom f ⊆ Q₁)
    (_hproper : (dom f).Nonempty)
    (hsub_nonempty : ∀ x ∈ Q₁, (∂[Q₁] f(x)).Nonempty) :
    ConvexOn ℝ Q₁ (withTopRealPart f) ∧
      LowerSemicontinuousOn (withTopRealPart f) Q₁ :=
  ⟨_root_.convexOn_of_constrainedSubdifferential_nonempty Q₁ f hQ₁_convex hsub_nonempty,
    _root_.lowerSemicontinuousOn_of_constrainedSubdifferential_nonempty Q₁ f hsub_nonempty⟩

/-- If at every feasible point the constrained subdifferential equals the convex hull of a
nonempty set, then it is nonempty at any given feasible point `x`. -/
theorem constrained_nonempty_of_eq_convexHull
    {Q₁ : Set E} {f : E → WithTop ℝ} {Y : E → Set E}
    {x : E} (hx : x ∈ Q₁)
    (hY_nonempty : ∀ x ∈ Q₁, (Y x).Nonempty)
    (hsubdiff : ∀ x ∈ Q₁, ∂[Q₁] f(x) = convexHull ℝ (Y x)) :
    (∂[Q₁] f(x)).Nonempty := by
  rw [hsubdiff x hx]
  exact convexHull_nonempty_iff.2 (hY_nonempty x hx)

/-- Suppose the effective domain of the proper function `f` lies in the convex set `Q₁`.
If at each `x ∈ Q₁` the constrained subdifferential equals the convex hull of the nonempty
set `Y x`, then the real representative of `f` is convex and lower semicontinuous on `Q₁`. -/
theorem convexOn_lsc_of_eq_convexHull
    {Q₁ : Set E} {f : E → WithTop ℝ}
    (Y : E → Set E)
    (hQ₁_convex : Convex ℝ Q₁)
    (hdom : dom f ⊆ Q₁)
    (hproper : (dom f).Nonempty)
    (hY_nonempty : ∀ x ∈ Q₁, (Y x).Nonempty)
    (hsubdiff : ∀ x ∈ Q₁, ∂[Q₁] f(x) = convexHull ℝ (Y x)) :
    ConvexOn ℝ Q₁ (withTopRealPart f) ∧
      LowerSemicontinuousOn (withTopRealPart f) Q₁ :=
  convexOn_lsc_of_nonempty hQ₁_convex hdom hproper fun _ hx ↦
    constrained_nonempty_of_eq_convexHull hx hY_nonempty hsubdiff

end Constrained

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `f` is finite at `x` and `g` is a subgradient at `y`, the increase of its real
representative from `x` to `y` is bounded by `‖g‖ * ‖y - x‖`. The affine support at `y`
gives the one-sided estimate by Cauchy–Schwarz. -/
theorem sub_le_norm_mul_of_mem_subdifferential
    {f : E → WithTop ℝ} {x y g : E} (hx : x ∈ dom f) (hg : g ∈ ∂ f(y)) :
    withTopRealPart f y - withTopRealPart f x ≤ ‖g‖ * ‖y - x‖ := by
  have hs := mem_subdifferential_iff.mp hg
  have hsupport : f y + (inner ℝ g (x - y) : WithTop ℝ) ≤ f x := hs.2 hx
  have hsupport_real : withTopRealPart f y + inner ℝ g (x - y) ≤ withTopRealPart f x := by
    rw [← coe_withTopRealPart hs.mem_dom, ← coe_withTopRealPart hx] at hsupport
    exact_mod_cast hsupport
  calc
    withTopRealPart f y - withTopRealPart f x ≤ inner ℝ g (y - x) := by
      have hinner : inner ℝ g (x - y) = -inner ℝ g (y - x) := by
        simp only [inner_sub_right, neg_sub]
      linarith only [hsupport_real, hinner]
    _ ≤ ‖g‖ * ‖y - x‖ := real_inner_le_norm _ _

/-- If every point of `S` admits a subgradient of norm at most `K`, the real representative
of `f` is Lipschitz on `S` with constant `Real.toNNReal K`. -/
theorem lipschitzOnWith_of_exists_subgradient_norm_le
    {f : E → WithTop ℝ} {S : Set E} {K : ℝ}
    (hsub : ∀ y ∈ S, ∃ g ∈ ∂ f(y), ‖g‖ ≤ K) :
    LipschitzOnWith (Real.toNNReal K) (withTopRealPart f) S := by
  refine LipschitzOnWith.of_le_add_mul' K ?_
  intro y hy x hx
  obtain ⟨g, hg, hnorm⟩ := hsub y hy
  obtain ⟨s, hs, _⟩ := hsub x hx
  have hx_dom : x ∈ dom f := (mem_subdifferential_iff.mp hs).mem_dom
  apply sub_le_iff_le_add'.mp
  rw [dist_eq_norm]
  exact (sub_le_norm_mul_of_mem_subdifferential hx_dom hg).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

private theorem subgradient_norm_le_on_ball
    {f : E → WithTop ℝ} {xStar y g : E} {ρ μ γ : ℝ}
    (hμ : 0 ≤ μ)
    (hsubgrad_bound :
      ∀ ⦃z s : E⦄, z ∈ Metric.ball xStar ρ → s ∈ ∂ f(z) → ‖s‖ ≤ μ * ‖z‖ + γ)
    (hy : y ∈ Metric.ball xStar ρ) (hg : g ∈ ∂ f(y)) :
    ‖g‖ ≤ μ * ‖xStar‖ + μ * ρ + γ := by
  have hy_ball : ‖y - xStar‖ < ρ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hy_norm : ‖y‖ ≤ ‖xStar‖ + ρ := by
    calc
      ‖y‖ = ‖(y - xStar) + xStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ = ‖xStar‖ + ‖y - xStar‖ := add_comm _ _
      _ ≤ ‖xStar‖ + ρ := add_le_add (le_refl _) hy_ball.le
  have hmul := mul_le_mul_of_nonneg_left hy_norm hμ
  exact (hsubgrad_bound hy hg).trans (by simpa only [mul_add] using add_le_add hmul (le_refl γ))

/-- Suppose the open ball `Metric.ball xStar ρ` lies in the effective domain of `f` and
every subgradient `s` on the ball satisfies the affine growth bound `‖s‖ ≤ μ * ‖z‖ + γ`
at its base point `z`, with `μ ≥ 0`. For points `x, y` on the ball and a subgradient at `y`,
the one-sided difference of real values is at most
`(μ * ‖xStar‖ + μ * ρ + γ) * ‖y - x‖`. The triangle inequality bounds `‖y‖` by `‖xStar‖ + ρ`. -/
theorem sub_le_mul_norm_of_subgradient_bound_on_ball
    {f : E → WithTop ℝ} {xStar x y g : E} {ρ μ γ : ℝ}
    (hμ : 0 ≤ μ)
    (hball_dom : Metric.ball xStar ρ ⊆ dom f)
    (hsubgrad_bound :
      ∀ ⦃z s : E⦄, z ∈ Metric.ball xStar ρ → s ∈ ∂ f(z) → ‖s‖ ≤ μ * ‖z‖ + γ)
    (hx : x ∈ Metric.ball xStar ρ) (hy : y ∈ Metric.ball xStar ρ)
    (hg : g ∈ ∂ f(y)) :
    withTopRealPart f y - withTopRealPart f x ≤
      (μ * ‖xStar‖ + μ * ρ + γ) * ‖y - x‖ :=
  (sub_le_norm_mul_of_mem_subdifferential (hball_dom hx) hg).trans
    (mul_le_mul_of_nonneg_right (subgradient_norm_le_on_ball hμ hsubgrad_bound hy hg)
      (norm_nonneg _))

/-- If every point of the open ball `Metric.ball xStar ρ` admits a subgradient and every such
subgradient satisfies `‖g‖ ≤ μ * ‖y‖ + γ` at its base point `y`, with `μ ≥ 0`, then
`withTopRealPart f` is Lipschitz on the ball with constant
`Real.toNNReal (μ * ‖xStar‖ + μ * ρ + γ)`. Each point supplies a bounded subgradient for
the one-sided metric estimate. -/
theorem lipschitzOnWith_of_subgradient_bound_on_ball
    {f : E → WithTop ℝ} {xStar : E} {ρ μ γ : ℝ}
    (hμ : 0 ≤ μ)
    (hsubgrad_nonempty : ∀ y ∈ Metric.ball xStar ρ, (∂ f(y)).Nonempty)
    (hsubgrad_bound :
      ∀ ⦃y g : E⦄, y ∈ Metric.ball xStar ρ → g ∈ ∂ f(y) → ‖g‖ ≤ μ * ‖y‖ + γ) :
    LipschitzOnWith (Real.toNNReal (μ * ‖xStar‖ + μ * ρ + γ))
      (withTopRealPart f) (Metric.ball xStar ρ) := by
  apply lipschitzOnWith_of_exists_subgradient_norm_le
  intro y hy
  obtain ⟨g, hg⟩ := hsubgrad_nonempty y hy
  exact ⟨g, hg, subgradient_norm_le_on_ball hμ hsubgrad_bound hy hg⟩

end WithTopConvexAnalysis
