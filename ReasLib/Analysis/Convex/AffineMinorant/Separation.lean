/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Linarith

/-!
# Separation by affine minorants

For a lower semicontinuous convex real-valued function on a real normed
space, every point strictly below its epigraph lies strictly below the
graph of some affine minorant. It follows that the function is the
pointwise supremum of its bundled real-valued affine minorants.
-/

public section

/-- For a convex lower semicontinuous real-valued function `f` on a real normed space,
a point strictly below its epigraph can be strictly separated by a bundled affine minorant. -/
lemma exists_affineMap_minorant_gt_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_closed : LowerSemicontinuous f) :
    ∀ (x0 : E) (μ0 : ℝ),
      μ0 < f x0 →
        ∃ h : AffineMap ℝ E ℝ, (∀ y : E, h y ≤ f y) ∧ μ0 < h x0 := by
  intro x0 μ0 hμ0
  obtain ⟨a, hμa, haf⟩ := exists_between hμ0
  obtain ⟨l, c, hle, heq⟩ :=
    ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ) (Set.mem_univ x0) haf isClosed_univ
      (hf_closed.lowerSemicontinuousOn Set.univ) hf_convex
  refine ⟨l.toLinearMap.toAffineMap + AffineMap.const ℝ E c, ?_, ?_⟩
  · intro y
    exact hle ⟨y, Set.mem_univ y⟩
  · change μ0 < l x0 + c
    have hvalue : l x0 + c = a := heq
    rwa [hvalue]

/-- A convex lower semicontinuous real-valued function on a real normed space is the
pointwise supremum of all its bundled affine minorants. -/
theorem closedConvex_eq_sSup_affineMap_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf_convex : ConvexOn ℝ Set.univ f) (hf_closed : LowerSemicontinuous f) :
    ∀ x : E,
      f x =
        sSup
          ((fun h : AffineMap ℝ E ℝ => h x) '' {h : AffineMap ℝ E ℝ | ∀ y : E, h y ≤ f y}) := by
  classical
  intro x
  set Sx : Set ℝ :=
    (fun h : AffineMap ℝ E ℝ => h x) '' {h : AffineMap ℝ E ℝ | ∀ y : E, h y ≤ f y}
  have hSx_bdd : BddAbove Sx := by
    refine ⟨f x, ?_⟩
    rintro z ⟨h, hh, rfl⟩
    exact hh x
  have hSx_nonempty : Sx.Nonempty := by
    obtain ⟨h, hh, _hx⟩ :=
      exists_affineMap_minorant_gt_of_lt f hf_convex hf_closed x (f x - 1) (by linarith)
    refine ⟨h x, ?_⟩
    exact ⟨h, hh, rfl⟩
  have hsSup_le : sSup Sx ≤ f x := by
    refine csSup_le hSx_nonempty ?_
    rintro z ⟨h, hh, rfl⟩
    exact hh x
  have hle_sSup : f x ≤ sSup Sx := by
    refine le_of_forall_lt ?_
    intro μ hμ
    obtain ⟨h, hh, hxμ⟩ := exists_affineMap_minorant_gt_of_lt f hf_convex hf_closed x μ hμ
    have hxmem : h x ∈ Sx := ⟨h, hh, rfl⟩
    have hxle : h x ≤ sSup Sx := le_csSup hSx_bdd hxmem
    exact lt_of_lt_of_le hxμ hxle
  exact le_antisymm hle_sSup hsSup_le
