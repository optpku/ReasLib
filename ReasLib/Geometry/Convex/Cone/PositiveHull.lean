/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Convex.Cone.Nonempty
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-! # Positive hulls of sets -/

@[expose] public section

open scoped Pointwise

namespace Set

variable {𝕜 E : Type*}

/-- The positive hull of `S` is the set of positive scalar multiples of points of `S`. -/
def positiveHull (𝕜 : Type*) [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E] (S : Set E) : Set E :=
  ({a : 𝕜 | 0 < a} : Set 𝕜) • S

/-- A point lies in the positive hull of `S` exactly when it is a strictly positive
scalar multiple of a point of `S`. -/
theorem mem_positiveHull_iff [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E] {S : Set E} {y : E} :
    y ∈ positiveHull 𝕜 S ↔ ∃ a : 𝕜, 0 < a ∧ ∃ x ∈ S, a • x = y :=
  Iff.rfl

/-- The positive hull of `S` is contained in every nonempty cone containing `S`. -/
theorem positiveHull_min [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E] {S C : Set E} (hSC : S ⊆ C)
    (hC : IsNonemptyCone 𝕜 C) : positiveHull 𝕜 S ⊆ C := by
  rintro y ⟨a, ha, x, hx, rfl⟩
  exact hC.2 ha <| hSC hx

section Field

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The positive hull of a convex set equals the carrier of its bundled convex cone hull. -/
theorem positiveHull_eq_hull {S : Set E} (hS : Convex 𝕜 S) :
    positiveHull 𝕜 S = (ConvexCone.hull 𝕜 S : Set E) := by
  ext y
  rw [mem_positiveHull_iff]
  constructor
  · rintro ⟨a, ha, x, hx, hxy⟩
    exact (ConvexCone.mem_hull_of_convex hS).2 ⟨a, ha, Set.mem_smul_set.2 ⟨x, hx, hxy⟩⟩
  · intro hy
    rcases (ConvexCone.mem_hull_of_convex hS).1 hy with ⟨a, ha, hy⟩
    rcases Set.mem_smul_set.1 hy with ⟨x, hx, hxy⟩
    exact ⟨a, ha, x, hx, hxy⟩

/-- Every point of `S` belongs to its positive hull, via the scalar `1`. -/
theorem subset_positiveHull {S : Set E} :
    S ⊆ positiveHull 𝕜 S := by
  intro x hx
  exact ⟨1, zero_lt_one, x, hx, one_smul 𝕜 x⟩

/-- The positive hull of a nonempty convex set is a nonempty convex cone. -/
theorem isNonemptyConvexCone_positiveHull {S : Set E}
    (hS_nonempty : Set.Nonempty S) (hS : Convex 𝕜 S) :
    IsNonemptyConvexCone 𝕜 (positiveHull 𝕜 S) := by
  rw [positiveHull_eq_hull hS]
  exact ConvexCone.toIsNonemptyConvexCone <|
    Set.Nonempty.mono ConvexCone.subset_hull hS_nonempty

/-- The positive hull of a nonempty convex set `S` is the least nonempty convex cone
containing `S`. -/
theorem positiveHull_isLeast {S : Set E}
    (hS_nonempty : Set.Nonempty S) (hS : Convex 𝕜 S) :
    IsLeast { C : Set E | IsNonemptyConvexCone 𝕜 C ∧ S ⊆ C } (positiveHull 𝕜 S) := by
  refine ⟨⟨isNonemptyConvexCone_positiveHull hS_nonempty hS, subset_positiveHull⟩, ?_⟩
  intro C hC
  exact positiveHull_min hC.2 hC.1.isNonemptyCone

end Field

end Set
