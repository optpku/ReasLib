/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Convexity of real-valued affine maps

A real-valued affine map is convex on every convex subset of its domain.
Equality at the midpoint of two distinct points rules out strict convexity
on any set containing such a pair. The module also gives convexity for an
inner product with a fixed vector plus a constant.
-/

public section

open scoped RealInnerProductSpace

universe u

/-- A real-valued affine map on a real module is convex on every convex subset of its domain.
It is the affine precomposition of the identity on the real line, restricted to the given set. -/
theorem AffineMap.convexOn {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) {s : Set E} (hs : Convex ℝ s) :
    ConvexOn ℝ s (f : E → ℝ) := by
  have hid : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x) := convexOn_id convex_univ
  have hf := (hid.comp_affineMap f).subset (by simp) hs
  exact hf.congr (fun _ _ ↦ rfl)

/-- A real-valued affine map on a real module is not strictly convex on a set containing
two distinct points, since it attains Jensen equality at their midpoint. -/
theorem AffineMap.not_strictConvexOn {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) {s : Set E} (hs : s.Nontrivial) :
    ¬ StrictConvexOn ℝ s (f : E → ℝ) := by
  intro hf
  obtain ⟨x, hx, y, hy, hxy⟩ := hs
  have hhalf_pos : 0 < (1 / 2 : ℝ) := by norm_num
  have hhalf_add : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hhalf_sub : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hmid : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
      (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y := by
    simpa only [AffineMap.lineMap_apply_module, hhalf_sub] using
      f.apply_lineMap x y (1 / 2)
  exact (ne_of_lt (hf.2 hx hy hxy hhalf_pos hhalf_pos hhalf_add)) hmid

/-- For a fixed vector `a` in a real inner product space and an offset `alpha : ℝ`, the function
`x ↦ alpha + ⟪a, x⟫` is convex on every convex set. The constant offset and the linear
functional `innerSL ℝ a` together give a real-valued affine map. -/
theorem convexOn_const_add_inner {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set E) (hs : Convex ℝ s) (alpha : ℝ) (a : E) :
    ConvexOn ℝ s (fun x ↦ alpha + ⟪a, x⟫) := by
  let f : E →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ E alpha + ((innerSL ℝ a).toLinearMap).toAffineMap
  refine (f.convexOn hs).congr ?_
  intro x _
  change alpha + innerSL ℝ a x = alpha + ⟪a, x⟫
  rw [innerSL_apply_apply]
