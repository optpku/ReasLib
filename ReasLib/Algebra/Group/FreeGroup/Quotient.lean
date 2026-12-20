/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Quotients of free groups on generating sets

For a generating subset `S` of a group `G`, the inclusion of `S` into `G`
extends to a surjective homomorphism from `FreeGroup S` to `G`. The first
isomorphism theorem identifies the quotient by its kernel with `G`.
On the class of a word, this isomorphism evaluates the word in `G`.
-/

@[expose] public section

universe u

namespace FreeGroup

/-- If a subset generates a group, the canonical lift from its free group is surjective. -/
theorem lift_surjective_of_closure_eq_top {G : Type u} [Group G] (S : Set G)
    (hS : Subgroup.closure S = (⊤ : Subgroup G)) :
    Function.Surjective (FreeGroup.lift (Subtype.val : S → G)) := by
  rwa [← MonoidHom.range_eq_top, ← FreeGroup.closure_eq_range]

/-- The quotient of the free group on a generating subset by the lift kernel is
isomorphic to the generated group. -/
noncomputable def quotient_of_generating_set {G : Type u} [Group G] (S : Set G)
    (hS : Subgroup.closure S = (⊤ : Subgroup G)) :
    (FreeGroup S ⧸ (FreeGroup.lift (Subtype.val : S → G)).ker) ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.lift (Subtype.val : S → G))
    (lift_surjective_of_closure_eq_top S hS)

/-- The quotient isomorphism evaluates a word class by the canonical lift. -/
@[simp] theorem quotient_of_generating_set_apply_mk {G : Type u} [Group G] (S : Set G)
    (hS : Subgroup.closure S = (⊤ : Subgroup G)) (x : FreeGroup S) :
    quotient_of_generating_set S hS (QuotientGroup.mk x) =
      FreeGroup.lift (Subtype.val : S → G) x :=
  rfl

end FreeGroup
