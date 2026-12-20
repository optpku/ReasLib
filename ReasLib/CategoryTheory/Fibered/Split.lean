/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Split cleavages and split fibred functors

A cleavage of a functor `p : S ⥤ C` chooses a strongly cartesian lift into each object
over a specified arrow into its image. In a split cleavage, the chosen lift over an
identity is the identity, and the chosen lift over a composite is the composite of
the successive chosen lifts. The arrow equalities use the corresponding equalities
of reindexed objects to identify their sources.

`Functor.Cleavage.IsSplit` expresses these laws, and `Functor.SplitCleavage` bundles a
cleavage with them. `Functor.IsFibered.Split` asserts that a functor admits a split
cleavage.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Opposite

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

variable {p : S ⥤ C}

/-- A cleavage is split when its chosen reindexing objects and chosen strongly cartesian arrows
are strictly closed under identities and composition. The arrow laws explicitly transport along
the preceding object equalities, so they compare ordinary morphisms rather than hiding the source
alignment in `HEq`. Strict functoriality of reindexing is derived from these lift-level laws. -/
@[stacks 02XW "intrinsic split cleavage"]
structure IsSplit (χ : p.Cleavage) : Prop where
  /-- The chosen reindexing object over an identity is the original fiber object. -/
  reindexObj_id (U : C) (x : p.Fiber U) :
    χ.reindexObj (𝟙 U) x = x
  /-- After aligning its source by `reindexObj_id`, the chosen cartesian arrow over an identity is
  the identity arrow. -/
  cartesianHom_id (U : C) (x : p.Fiber U) :
    eqToHom (congrArg Subtype.val (reindexObj_id U x)).symm ≫
        χ.cartesianHom (𝟙 U) x =
      𝟙 x.1
  /-- The chosen reindexing object over a composite is obtained by the two successive chosen
  reindexings. -/
  reindexObj_comp ⦃U V W : C⦄ (f : V ⟶ U) (g : W ⟶ V) (x : p.Fiber U) :
    χ.reindexObj (g ≫ f) x =
      χ.reindexObj g (χ.reindexObj f x)
  /-- After aligning its source by `reindexObj_comp`, the chosen cartesian arrow over a composite
  is the composite of the two chosen cartesian arrows. -/
  cartesianHom_comp ⦃U V W : C⦄ (f : V ⟶ U) (g : W ⟶ V) (x : p.Fiber U) :
    eqToHom (congrArg Subtype.val (reindexObj_comp f g x)).symm ≫
        χ.cartesianHom (g ≫ f) x =
      χ.cartesianHom g (χ.reindexObj f x) ≫ χ.cartesianHom f x

/- Proof strategy: apply `Functor.ext` with object components `hχ.reindexObj_id U`; use
`Cleavage.reindexMap.fac`, `hχ.cartesianHom_id`, and cartesian-arrow uniqueness to identify the
transported morphism actions. -/

/- Proof strategy: apply `Functor.ext` with object components `hχ.reindexObj_comp f g`; use
`Cleavage.reindexMap.fac` twice, `hχ.cartesianHom_comp`, and cartesian-arrow uniqueness for the
transported morphism actions. -/

end Functor.Cleavage

namespace Functor

/-- A splitting of `p : S ⥤ C`: chosen strongly cartesian lifts whose source objects and arrows
are strictly the identity lifts and composites of the previously chosen lifts.

This is the intrinsic data owner. Co-Grothendieck presentations and pseudofunctors are semantic
models derived from it, while strict functoriality of reindexing is a theorem rather than the
primitive splitting datum. -/
@[stacks 02XW "split cleavage data"]
structure SplitCleavage (p : S ⥤ C) where
  /-- The underlying choice of strongly cartesian lifts. -/
  toCleavage : p.Cleavage
  /-- The chosen lift objects and arrows are strictly closed under identities and composition. -/
  isSplit : toCleavage.IsSplit

namespace SplitCleavage

variable {p : S ⥤ C}

/-- A split cleavage can be used wherever an ordinary cleavage is expected. -/
instance : CoeOut p.SplitCleavage p.Cleavage where
  coe χ := χ.toCleavage

/- Proof strategy: apply `Functor.Cleavage.isFibered χ.toCleavage`. -/

end SplitCleavage

/-- A functor is split fibred when it admits chosen strongly cartesian lifts that themselves are
strictly closed under identity and composition. -/
@[stacks 02XW]
class IsFibered.Split (p : S ⥤ C) : Prop where
  /-- Existence of a cleavage satisfying the strict lift-level identity and composition laws. -/
  exists_splitCleavage : Nonempty p.SplitCleavage

namespace IsFibered.Split

/- Proof strategy: choose `χ` from `hp.exists_splitCleavage` and apply `χ.isFibered`. -/

end IsFibered.Split

/- Proof strategy: apply `IsFibered.Split.isFibered inferInstance`. -/

end Functor
end CategoryTheory
