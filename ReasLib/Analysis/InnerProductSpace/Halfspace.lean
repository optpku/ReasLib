/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Half-spaces in real inner product spaces

The closed half-space determined by a normal vector and an offset, expressed as the
sublevel set of the associated inner-product functional.
-/

universe u

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed half-space with normal vector `a` and offset `b`, the set of points `x`
such that `⟪a, x⟫ ≤ b`. -/
public noncomputable def halfSpace (a : E) (b : ℝ) : Set E :=
  (innerSL ℝ a) ⁻¹' Set.Iic b

/-- A point lies in the closed half-space `halfSpace a b` exactly when its inner product
with the normal vector `a` is at most the offset `b`. -/
public theorem mem_halfSpace_iff {a x : E} {b : ℝ} :
    x ∈ halfSpace a b ↔ ⟪a, x⟫ ≤ b := by
  simp [halfSpace]
