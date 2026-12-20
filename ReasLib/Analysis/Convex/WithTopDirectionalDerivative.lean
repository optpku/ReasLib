/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.DirectionalDerivative
public import ReasLib.Analysis.Convex.WithTopFunction
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Affine
public import ReasLib.Analysis.Convex.ClosedWithTopFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Right directional derivatives on the effective domain

At an interior point of the effective domain of a convex function with
values in `WithTop ℝ`, every direction stays feasible for sufficiently small
positive steps and the real secant slopes converge to a finite limit.
For a closed convex function the resulting map of directions is sublinear.
In the direction of any feasible point, its value is bounded above by
the difference in function values.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 3.
-/

public section

universe u

open Filter Set
open scoped Topology WithTopConvexAnalysis

namespace WithTopConvexAnalysis

variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- If the real representative of an `ℝ ∪ {+∞}`-valued function is convex on its effective
domain, then at any interior point the function has a finite right directional derivative
in every direction. The forward ray stays in the effective domain for all sufficiently
small positive steps, and the real secant slopes converge as the step tends to zero from
above. -/
theorem exists_tendsto_rightDirectionalSlope
    {f : E → WithTop ℝ}
    (hf : ConvexOn ℝ (dom f) (withTopRealPart f))
    {x p : E} (hx : x ∈ interior (dom f)) :
    ∃ d : ℝ,
      (∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f) ∧
        Tendsto
          (fun α : ℝ ↦
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
          (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  let g : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (x + p)
  let S : Set ℝ := g ⁻¹' dom f
  let φ : ℝ → ℝ := withTopRealPart f ∘ g
  have hg_apply (α : ℝ) : g α = x + α • p := by
    simp only [g, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  have hphi : φ = fun α : ℝ ↦ withTopRealPart f (x + α • p) := by
    funext α
    change withTopRealPart f (g α) = _
    rw [hg_apply]
  -- Restrict convexity to the affine line through x in direction p.
  have hconv : ConvexOn ℝ S φ := hf.comp_affineMap g
  have hcont : Continuous g := AffineMap.lineMap_continuous
  have hg_zero : g (0 : ℝ) = x := by simp [hg_apply]
  have hS_nhds : S ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (hg_zero.symm ▸ mem_interior_iff_mem_nhds.mp hx)
  have hS0 : (0 : ℝ) ∈ interior S := mem_interior_iff_mem_nhds.mpr hS_nhds
  -- The interior hypothesis supplies a backward point on the line, giving a lower bound
  -- for the monotone positive secant slopes of the convex slice.
  let d : ℝ := sInf (slope φ 0 '' {α ∈ S | (0 : ℝ) < α})
  have hderiv : HasDerivWithinAt φ d (Ioi (0 : ℝ)) 0 :=
    hconv.hasDerivWithinAt_sInf_slope_of_mem_interior hS0
  have hS_right : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α ∈ S :=
    nhdsWithin_le_nhds hS_nhds
  refine ⟨d, hS_right.mono ?_, ?_⟩
  · intro α hα
    change g α ∈ dom f at hα
    rwa [hg_apply] at hα
  -- Convert the right derivative into the real secant-slope limit.
  rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi (0 : ℝ) by simp)] at hderiv
  simpa only [hphi, slope_fun_def_field, zero_smul, add_zero, sub_zero] using hderiv

end WithTopConvexAnalysis

namespace ConvexOn

variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- If the real representative of an `ℝ ∪ {+∞}`-valued function is convex on its effective
domain, then its canonical `EReal` embedding is directionally differentiable in every
direction at each interior point of the effective domain. -/
theorem directionallyDifferentiableAt_of_memInterior
    {f : E → WithTop ℝ}
    (hf : ConvexOn ℝ (dom f) (withTopRealPart f))
    {x p : E} (hx : x ∈ interior (dom f)) :
    DirectionallyDifferentiableAt (withTopToEReal ∘ f) x p := by
  have hfinite {y : E} (hy : y ∈ dom f) :
      (withTopToEReal ∘ f) y ≠ ⊤ ∧ (withTopToEReal ∘ f) y ≠ ⊥ :=
    ⟨withTopToEReal_ne_top_of_mem_dom hy, withTopToEReal_ne_bot_of_mem_dom hy⟩
  obtain ⟨d, hdom, htendsto⟩ :=
    WithTopConvexAnalysis.exists_tendsto_rightDirectionalSlope (p := p) hf hx
  refine ⟨d, hfinite (interior_subset hx), hdom.mono (fun _ hα ↦ hfinite hα), ?_⟩
  have hderiv :
      HasDerivWithinAt
        (fun α ↦ extendedRealRealPart (withTopToEReal ∘ f) (x + α • p))
        d (Ioi (0 : ℝ)) 0 := by
    have hslice :
        (fun α : ℝ ↦ extendedRealRealPart (withTopToEReal ∘ f) (x + α • p)) =
          fun α : ℝ ↦ withTopRealPart f (x + α • p) := by
      funext α
      change EReal.toReal (withTopToEReal (f (x + α • p))) = (f (x + α • p)).untop₀
      cases f (x + α • p) <;> rfl
    rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi (0 : ℝ) by simp), hslice]
    simpa only [slope_fun_def_field, zero_smul, add_zero, sub_zero] using htendsto
  exact hderiv.Ici_of_Ioi

/-- If the real representative of an `ℝ ∪ {+∞}`-valued function is convex on its effective
domain, then its canonical `EReal` embedding has a finite right directional derivative in
every direction at each interior point of the effective domain. -/
theorem exists_hasDirectionalDerivAt_of_memInterior
    {f : E → WithTop ℝ}
    (hf : ConvexOn ℝ (dom f) (withTopRealPart f))
    {x p : E} (hx : x ∈ interior (dom f)) :
    ∃ d : ℝ, HasDirectionalDerivAt (withTopToEReal ∘ f) x p d :=
  directionallyDifferentiableAt_iff_exists_hasDirectionalDerivAt.mp
    (hf.directionallyDifferentiableAt_of_memInterior hx)

end ConvexOn

section

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

namespace WithTopConvexAnalysis

section
variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- At an interior effective-domain point of a closed convex function, the right secant
quotients converge to a finite limit in each direction, and the forward ray stays in the
effective domain for sufficiently small positive steps. -/
lemma exists_directionalSlope_of_mem_interior
    {f : V → WithTop ℝ} (hf : ClosedConvexFunction f) {x : V}
    (hx : x ∈ interior (dom f)) :
    ∃ d : V → ℝ,
      (∀ p : V, ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f) ∧
        ∀ p : V,
          Filter.Tendsto
            (fun α : ℝ ↦
              (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p)) := by
  -- Choose the directional limit supplied by the earlier one-dimensional secant theorem in each
  -- direction.
  choose d hdDom hdSecant using
    fun p : V ↦
      (WithTopConvexAnalysis.exists_tendsto_rightDirectionalSlope
        hf.convexOn_withTopRealPart hx :
        ∃ d : ℝ,
          (∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f) ∧
            Filter.Tendsto
              (fun α : ℝ ↦
                (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
              (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds d))
  exact ⟨d, hdDom, hdSecant⟩

end

/-- The zero direction has zero directional-slope value for every
directional-slope model. -/
private lemma directionalSlopeChoice_zero
    {f : V → WithTop ℝ} {x : V}
    {d : V → ℝ}
    (hsecant :
      ∀ p : V,
        Filter.Tendsto
          (fun α : ℝ ↦
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p))) :
    d (0 : V) = 0 := by
  -- The zero direction gives the constant zero secant quotient, so its limit must be `0`.
  have hconst :
      Filter.Tendsto
        (fun α : ℝ ↦
          (withTopRealPart f (x + α • (0 : V)) - withTopRealPart f x) / α)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
    simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ)) _ _)
  exact tendsto_nhds_unique (hsecant 0) hconst

/-- Rescaling the direction by a positive scalar rescales the chosen
directional slope by the same factor. -/
lemma directionalSlope_smul_of_pos
    {f : V → WithTop ℝ} {x : V}
    {d : V → ℝ}
    (hsecant :
      ∀ p : V,
        Filter.Tendsto
          (fun α : ℝ ↦
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p)))
    {c : ℝ} (hc : 0 < c) (p : V) :
    d (c • p) = c * d p := by
  let secant : V → ℝ → ℝ := fun q α ↦
    (withTopRealPart f (x + α • q) - withTopRealPart f x) / α
  have hscale :
      Filter.Tendsto (fun α : ℝ ↦ c * α)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    simpa [zero_mul] using
      Filter.TendstoNhdsWithinIoi.const_mul hc
        (show Filter.Tendsto (fun α : ℝ ↦ α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) from
            Filter.tendsto_id'.2 le_rfl)
  have hcomp :
      Filter.Tendsto (fun α : ℝ ↦ secant p (c * α))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p)) :=
    (hsecant p).comp hscale
  have hpos :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
    simpa using
      (eventually_mem_nhdsWithin :
        ∀ᶠ α : ℝ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
  have heq :
      (fun α : ℝ ↦ secant (c • p) α) =ᶠ[𝓝[>] (0 : ℝ)]
        fun α ↦ c * secant p (c * α) := by
    filter_upwards [hpos] with α hα
    have hαne : α ≠ 0 := ne_of_gt hα
    have hcαne : c * α ≠ 0 := mul_ne_zero hc.ne' hαne
    have hrewrite :
        secant (c • p) α = c * secant p (c * α) := by
      dsimp [secant]
      rw [smul_smul, mul_comm]
      field_simp [hαne, hcαne]
    exact hrewrite
  have hscaled :
      Filter.Tendsto (fun α : ℝ ↦ c * secant p (c * α))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (c * d p)) :=
    hcomp.const_mul c
  exact tendsto_nhds_unique (hsecant (c • p)) (hscaled.congr' heq.symm)

variable [TopologicalSpace V]

/-- The chosen directional-slope model is subadditive. -/
private lemma directionalSlopeChoice_add_le
    {f : V → WithTop ℝ} (hf : ClosedConvexFunction f) {x : V}
    {d : V → ℝ}
    (hdom :
      ∀ p : V,
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f)
    (hsecant :
      ∀ p : V,
        Filter.Tendsto
          (fun α : ℝ ↦
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p))) :
    ∀ p q : V, d (p + q) ≤ d p + d q := by
  let secant : V → ℝ → ℝ := fun p α ↦
    (withTopRealPart f (x + α • p) - withTopRealPart f x) / α
  have hscaleTwo :
      Filter.Tendsto (fun α : ℝ ↦ (2 : ℝ) * α)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    simpa using
      Filter.TendstoNhdsWithinIoi.const_mul (by norm_num)
        (show Filter.Tendsto (fun α : ℝ ↦ α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) from
            Filter.tendsto_id'.2 le_rfl)
  have hdomTwo :
      ∀ p : V, ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + ((2 : ℝ) * α) • p ∈ dom f := by
    intro p
    exact hscaleTwo.eventually (hdom p)
  have hpos :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
    simpa using
      (eventually_mem_nhdsWithin :
        ∀ᶠ α : ℝ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
  intro p q
  have hEventually :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        secant (p + q) α ≤ secant p ((2 : ℝ) * α) + secant q ((2 : ℝ) * α) := by
    filter_upwards [hdom (p + q), hdomTwo p, hdomTwo q, hpos] with α hαpq hαp hαq hα
    have hconv :
        withTopRealPart f (x + α • (p + q)) ≤
          (1 / 2 : ℝ) * withTopRealPart f (x + ((2 : ℝ) * α) • p) +
            (1 / 2 : ℝ) * withTopRealPart f (x + ((2 : ℝ) * α) • q) := by
      have hmid :
          (1 / 2 : ℝ) • (x + ((2 : ℝ) * α) • p) +
              (1 / 2 : ℝ) • (x + ((2 : ℝ) * α) • q) =
            x + α • (p + q) := by
        module
      have hconvOn := hf.convexOn_withTopRealPart
      have :=
        hconvOn.2 hαp hαq
          (show 0 ≤ (1 / 2 : ℝ) by norm_num)
          (show 0 ≤ (1 / 2 : ℝ) by norm_num)
          (show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num)
      rw [hmid] at this
      simpa [smul_add, add_assoc] using this
    have hnum :
        withTopRealPart f (x + α • (p + q)) - withTopRealPart f x ≤
          (withTopRealPart f (x + ((2 : ℝ) * α) • p) - withTopRealPart f x) / 2 +
            (withTopRealPart f (x + ((2 : ℝ) * α) • q) - withTopRealPart f x) / 2 := by
      linarith
    refine (div_le_iff₀ hα).2 ?_
    have hrewrite :
        α * (secant p ((2 : ℝ) * α) + secant q ((2 : ℝ) * α)) =
          (withTopRealPart f (x + ((2 : ℝ) * α) • p) - withTopRealPart f x) / 2 +
            (withTopRealPart f (x + ((2 : ℝ) * α) • q) - withTopRealPart f x) / 2 := by
      dsimp [secant]
      field_simp [hα.ne']
    calc
      withTopRealPart f (x + α • (p + q)) - withTopRealPart f x
          ≤
            (withTopRealPart f (x + ((2 : ℝ) * α) • p) - withTopRealPart f x) / 2 +
              (withTopRealPart f (x + ((2 : ℝ) * α) • q) - withTopRealPart f x) / 2 := hnum
      _ = α * (secant p ((2 : ℝ) * α) + secant q ((2 : ℝ) * α)) := hrewrite.symm
      _ = (secant p ((2 : ℝ) * α) + secant q ((2 : ℝ) * α)) * α := by ring
  have hp :
      Filter.Tendsto (fun α : ℝ ↦ secant p ((2 : ℝ) * α))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p)) :=
    (hsecant p).comp hscaleTwo
  have hq :
      Filter.Tendsto (fun α : ℝ ↦ secant q ((2 : ℝ) * α))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d q)) :=
    (hsecant q).comp hscaleTwo
  exact le_of_tendsto_of_tendsto (hsecant (p + q)) (hp.add hq) hEventually

/-- The directional-slope model chosen at an interior point is sublinear
on the ambient real module. -/
lemma directionalSlope_isSublinear
    {f : V → WithTop ℝ} (hf : ClosedConvexFunction f) {x : V}
    (_hx : x ∈ interior (dom f))
    {d : V → ℝ}
    (hdom :
      ∀ p : V,
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f)
    (hsecant :
      ∀ p : V,
        Filter.Tendsto
          (fun α : ℝ ↦
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p))) :
    d (0 : V) = 0 ∧
      (∀ c : ℝ, 0 < c → ∀ p : V, d (c • p) = c * d p) ∧
      ∀ p q : V, d (p + q) ≤ d p + d q := by
  refine ⟨directionalSlopeChoice_zero hsecant, ?_, ?_⟩
  · intro c hc p
    -- Positive homogeneity follows by reparameterizing the secant limit.
    exact directionalSlope_smul_of_pos hsecant hc p
  · intro p q
    -- Convexity on midpoint secants gives subadditivity after passing to the limit.
    exact directionalSlopeChoice_add_le hf hdom hsecant p q

/-- The directional-slope model at an interior point is bounded above by
the secant slope to any other feasible point. -/
lemma directionalSlope_le_pointDiff
    {f : V → WithTop ℝ} (hf : ClosedConvexFunction f) {x : V}
    (hx : x ∈ interior (dom f))
    {d : V → ℝ}
    (hdom :
      ∀ p : V,
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f)
    (hsecant :
      ∀ p : V,
        Filter.Tendsto
          (fun α : ℝ ↦
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p)))
    {y : V} (hy : y ∈ dom f) :
    d (y - x) ≤ withTopRealPart f y - withTopRealPart f x := by
  by_cases hyx : y = x
  · subst hyx
    simp [directionalSlopeChoice_zero hsecant]
  let p : V := y - x
  let line : ℝ →ᵃ[ℝ] V := AffineMap.lineMap x y
  let S : Set ℝ := line ⁻¹' dom f
  let g : ℝ → ℝ := withTopRealPart f ∘ line
  have hline_apply (α : ℝ) : line α = x + α • p := by
    -- Rewrite the affine line through `x` and `y` in displacement form.
    simpa only [add_comm] using (AffineMap.lineMap_apply_module' x y α)
  have hconv : ConvexOn ℝ S g := by
    -- Restrict the finite real part of `f` to the scalar segment joining `x` and `y`.
    simpa [S, g] using hf.convexOn_withTopRealPart.comp_affineMap line
  have hzero_mem : (0 : ℝ) ∈ S := by
    simpa [S, hline_apply] using (interior_subset hx : x ∈ dom f)
  have hone_mem : (1 : ℝ) ∈ S := by
    simpa [S, hline_apply, p] using hy
  have hderiv_Ioi : HasDerivWithinAt g (d p) (Set.Ioi (0 : ℝ)) 0 := by
    -- Read the secant-limit hypothesis as the right derivative of the scalar slice.
    rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Set.Ioi (0 : ℝ) by simp)]
    simpa [g, hline_apply, slope_fun_def_field] using hsecant p
  -- Convexity bounds the right derivative by the endpoint secant slope of the slice.
  simpa [g, hline_apply, p, slope_def_field] using
    hconv.le_slope_of_hasDerivWithinAt_Ioi hzero_mem hone_mem zero_lt_one hderiv_Ioi

end WithTopConvexAnalysis

end
