/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import ReasLib.Analysis.Convex.PolarSet
public import ReasLib.Analysis.Convex.RecessionCone.Set
import ReasLib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lineality and polar sets

If a set contains zero and equals its bipolar, its lineality submodule is the
orthogonal complement of the direction of the affine span of its polar. Thus
a vector is a recession direction in both signs exactly when its inner
product with every vector in the polar vanishes.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 14.
-/

public section

open scoped Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a set contains zero, a vector is orthogonal to the direction of its affine span exactly
when its inner product with every point of the set vanishes. -/
theorem mem_orthogonal_direction_affineSpan_iff {S : Set E} (h0S : 0 ∈ S) (x : E) :
    x ∈ (affineSpan ℝ S).directionᗮ ↔ ∀ y ∈ S, inner ℝ y x = 0 := by
  have hdir : (affineSpan ℝ S).direction = Submodule.span ℝ S := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ h0S]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨y, hy, by simp⟩
  rw [hdir, Submodule.mem_orthogonal_span_iff]

/-- For a set containing zero and equal to its bipolar, the lineality submodule is the
orthogonal complement of the direction of the affine span of its polar. -/
theorem Set.linealitySubmodule_eq_orthogonal_direction_polarSet
    {S : Set E} (h0S : 0 ∈ S) (hSS : (Sᵒ⊙)ᵒ⊙ = S) :
    linealitySubmodule ℝ S = (affineSpan ℝ (Sᵒ⊙)).directionᗮ := by
  ext x
  rw [mem_linealitySubmodule_iff, mem_linealitySpace_iff,
    mem_orthogonal_direction_affineSpan_iff (S := Sᵒ⊙) (Set.zero_mem_polarSet S) x]
  constructor
  · intro hx y hy
    -- Every scalar multiple of `x` stays in `S`, so a nonzero pairing would violate polarity.
    by_contra hxy
    let a : ℝ := 2 / inner ℝ y x
    have hax : a • x ∈ S := by
      simpa [a] using hx h0S a
    have hpolar : inner ℝ y (a • x) ≤ 1 := Set.mem_polarSet_iff_forall_inner_left_le_one.mp hy _ hax
    have htwo : inner ℝ y (a • x) = 2 := by
      calc
        inner ℝ y (a • x) = a * inner ℝ y x := by rw [inner_smul_right]
        _ = 2 := by
          dsimp [a]
          field_simp [hxy]
    linarith
  · intro hx z hz a
    have hzax : z + a • x ∈ (Sᵒ⊙)ᵒ⊙ := by
      rw [Set.mem_polarSet_iff_forall_inner_left_le_one]
      intro y hy
      have hyz : inner ℝ z y ≤ 1 := by
        simpa [real_inner_comm] using Set.mem_polarSet_iff_forall_inner_left_le_one.mp hy z hz
      have hyx : inner ℝ x y = 0 := by
        simpa [real_inner_comm] using hx y hy
      calc
        inner ℝ (z + a • x) y = inner ℝ z y + a * inner ℝ x y := by
          simp [inner_add_left, inner_smul_left]
        _ = inner ℝ z y := by rw [hyx, mul_zero, add_zero]
        _ ≤ 1 := hyz
    simpa [hSS] using hzax
