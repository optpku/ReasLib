/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Continuously differentiable convex functions

`ConvexC1On` combines continuous differentiability and convexity on a set.
Its concave counterpart applies the same predicate to the negative function.
The module proves preservation of `C¹` convexity under nonnegative linear
combinations and precomposition by continuous affine maps on the preimage
of the original set.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 2.
-/

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function is `C¹` convex on `Q` if it is continuously differentiable
on `Q` and convex there. Convexity on `Q` includes convexity of the set `Q`. -/
abbrev ConvexC1On (Q : Set E) (f : E → ℝ) : Prop :=
  ContDiffOn ℝ 1 f Q ∧ ConvexOn ℝ Q f

/-- A real-valued function is `C¹` concave on `Q` if its negative is `C¹` convex on `Q`. -/
abbrev ConcaveC1On (Q : Set E) (f : E → ℝ) : Prop :=
  ConvexC1On Q (-f)

variable {Q : Set E} {f : E → ℝ}

/-- A `C¹` convex function on `Q` is continuously differentiable on `Q`. -/
theorem convexC1On_contDiffOn (hf : ConvexC1On Q f) : ContDiffOn ℝ 1 f Q :=
  hf.1

/-- A `C¹` convex function on `Q` is convex on `Q`. -/
theorem convexC1On_convexOn (hf : ConvexC1On Q f) : ConvexOn ℝ Q f :=
  hf.2

/-- Multiplication by a nonnegative real scalar preserves `C¹` convexity on `Q`. -/
theorem ConvexC1On.smul
    {Q : Set E} {f : E → ℝ} (hf : ConvexC1On Q f) {α : ℝ} (hα : 0 ≤ α) :
    ConvexC1On Q (α • f) := by
  refine ⟨?_, ?_⟩
  · exact (convexC1On_contDiffOn hf).const_smul α
  · exact (convexC1On_convexOn hf).smul hα

/-- The pointwise sum of two `C¹` convex functions on `Q` is `C¹` convex on `Q`. -/
theorem ConvexC1On.add
    {Q : Set E} {f g : E → ℝ} (hf : ConvexC1On Q f) (hg : ConvexC1On Q g) :
    ConvexC1On Q (f + g) := by
  refine ⟨?_, ?_⟩
  · exact (convexC1On_contDiffOn hf).add (convexC1On_contDiffOn hg)
  · simpa using (convexC1On_convexOn hf).add (convexC1On_convexOn hg)

/-- A linear combination of two `C¹` convex functions on `Q` with nonnegative real
coefficients is `C¹` convex on `Q`. -/
theorem ConvexC1On.nonneg_combo
    {Q : Set E} {f₁ f₂ : E → ℝ} (hf₁ : ConvexC1On Q f₁) (hf₂ : ConvexC1On Q f₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ConvexC1On Q (α • f₁ + β • f₂) := by
  exact (hf₁.smul hα).add (hf₂.smul hβ)

/-- Precomposing a `C¹` convex function on `Q` with a continuous affine map `g`
gives a `C¹` convex function on the preimage of `Q` under `g`. -/
theorem ConvexC1On.comp_continuousAffineMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {f : E → ℝ} (hf : ConvexC1On Q f)
    (g : F →ᴬ[ℝ] E) :
    ConvexC1On (g ⁻¹' Q) (f ∘ g) := by
  refine ⟨?_, ?_⟩
  · exact (convexC1On_contDiffOn hf).comp g.contDiff.contDiffOn (fun _ hx ↦ hx)
  · simpa using (convexC1On_convexOn hf).comp_affineMap (g : F →ᵃ[ℝ] E)

/-- A `C¹` concave function on `Q` is continuously differentiable on `Q`. -/
theorem concaveC1On_contDiffOn (hf : ConcaveC1On Q f) : ContDiffOn ℝ 1 f Q := by
  simpa using (convexC1On_contDiffOn hf).neg

/-- A `C¹` concave function on `Q` is concave on `Q`. -/
theorem concaveC1On_concaveOn (hf : ConcaveC1On Q f) : ConcaveOn ℝ Q f := by
  simpa using (convexC1On_convexOn hf).neg
