module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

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
