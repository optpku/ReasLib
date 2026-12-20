/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Action.Concrete

/-!
# Restricting group actions to stable subsets

If every element of `G` sends a subset of a bundled `G`-set into itself,
`Action.ofStableSubset` equips the subset with the restricted action.
The action on an element is its ambient translate, viewed in the subset
using the stability hypothesis. `Action.stableSubsetInclusion` bundles
the subtype inclusion as an equivariant map into the ambient action.
-/

@[expose] public section

universe u

open CategoryTheory

namespace Action

variable {G : Type u} [Group G]

/-- The restriction of a bundled `G`-action to a `G`-stable subset of its carrier. -/
def ofStableSubset (U : Action (Type u) G) (O : Set U.V)
    (hO : ∀ g : G, Set.MapsTo (fun x : U.V ↦ U.ρ g x) O O) : Action (Type u) G where
  V := O
  ρ :=
    { toFun g := End.of (TypeCat.ofHom (fun x : O ↦ (⟨U.ρ g x.1, hO g x.2⟩ : O)))
      map_one' := by
        apply End.ext
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        exact congrArg (fun e : End U.V ↦ e x.1) U.ρ.map_one
      map_mul' := by
        intro g h
        apply End.ext
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        exact congrArg (fun e : End U.V ↦ e x.1) (U.ρ.map_mul g h) }

/-- The restricted action sends a subtype element to its ambient translate. -/
@[simp]
theorem ofStableSubset_ρ_apply (U : Action (Type u) G) (O : Set U.V)
    (hO : ∀ g : G, Set.MapsTo (fun x : U.V ↦ U.ρ g x) O O) (g : G) (x : O) :
    (ofStableSubset U O hO).ρ g x = ⟨U.ρ g x.1, hO g x.2⟩ := rfl

/-- The subtype inclusion of a stable subset is an equivariant morphism. -/
def stableSubsetInclusion (U : Action (Type u) G) (O : Set U.V)
    (hO : ∀ g : G, Set.MapsTo (fun x : U.V ↦ U.ρ g x) O O) :
    ofStableSubset U O hO ⟶ U where
  hom := TypeCat.ofHom (Subtype.val : O → U.V)
  comm := by
    intro g
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- The underlying map of the stable-subset inclusion is `Subtype.val`. -/
@[simp]
theorem stableSubsetInclusion_apply (U : Action (Type u) G) (O : Set U.V)
    (hO : ∀ g : G, Set.MapsTo (fun x : U.V ↦ U.ρ g x) O O) (x : O) :
    (stableSubsetInclusion U O hO).hom x = x.1 := rfl

end Action
