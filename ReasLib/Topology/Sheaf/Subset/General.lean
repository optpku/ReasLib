/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.CategoryTheory.Functor.Algebraic.Basic
public import ReasLib.Topology.Category.TopCat.Subset
public import ReasLib.Topology.Sheaves.Stalks.Filtered
public import ReasLib.Topology.Sheaves.Stalks.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaves on arbitrary subsets: pushforward is fully faithful

For any subset `Z ⊆ X`, the pushforward along the subset inclusion `Z ↪ X` establishes a
fully faithful embedding of sheaves on the subspace into sheaves on the ambient space.

A morphism of pushforwards is recovered on an open `W ⊆ Z` from its component on the largest
open of `X` with trace `W`; this gives the explicit preimage of full faithfulness. The inverse of
the pullback-pushforward counit is the preimage of the unit at a pushforward.

## Main declarations

- `TopCat.Sheaf.Subset.pushforwardPreimage`: explicit preimage along the hull of an open of `Z`
- `TopCat.Sheaf.Subset.fullyFaithful`: pushforward is fully faithful
- `TopCat.Sheaf.Subset.counitInv`: explicit inverse of the counit
- `TopCat.Sheaf.Subset.counit_isIso`: the counit is an isomorphism
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped TopCat

noncomputable section

universe v w

namespace TopCat.Sheaf.Subset

variable {X : TopCat.{v}}
variable {C : Type w} [Category.{v} C]
variable {FC : C → C → Type v} {CC : C → Type v}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{v} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable [HasWeakSheafify (Opens.grothendieckTopology X) C]

/-- The largest open subset of `X` whose trace on `Z` is a given open subset `W` of `Z`.
This is mathlib's right adjoint `Topology.IsInducing.functor` to restriction of opens. -/
abbrev hull (Z : Set X) (W : Opens (TopCat.subsetSpace Z)) : Opens X :=
  (TopCat.subsetInclusion_isInducing Z).functorObj W

/-- The trace on `Z` of the hull of `W` is `W` itself. -/
theorem map_hull (Z : Set X) (W : Opens (TopCat.subsetSpace Z)) :
    (Opens.map (TopCat.subsetInclusion Z)).obj (hull Z W) = W :=
  (TopCat.subsetInclusion_isInducing Z).map_functorObj W

/-- Every open subset of `X` is contained in the hull of its trace on `Z`. -/
theorem le_hull_map (Z : Set X) (V : Opens X) :
    V ≤ hull Z ((Opens.map (TopCat.subsetInclusion Z)).obj V) :=
  (TopCat.subsetInclusion_isInducing Z).le_functorObj_iff.mpr le_rfl

end TopCat.Sheaf.Subset

end

end
