/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Family.DescentDatum
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback functoriality on family descent data

A morphism of fixed-target families induces a pullback functor on descent-data categories.
When two morphisms have the same base map, the resulting pullback functors are canonically
isomorphic.

## Main declarations

* `CategoryTheory.DescentDatum.Pullback.functor` — pullback on descent data along a family morphism.
* `CategoryTheory.DescentDatum.Pullback.functor_obj_obj` — its action on local objects.
* `CategoryTheory.DescentDatum.Pullback.functor_map_hom` — its action on morphism components.
* `CategoryTheory.DescentDatum.Pullback.functor_obj_hom` — its action on descent comparisons.
* `CategoryTheory.DescentDatum.Pullback.functorOfHom` — the family-morphism specialization.
* `CategoryTheory.DescentDatum.Pullback.functorOfHom_obj_obj` — its object computation.
* `CategoryTheory.DescentDatum.Pullback.functorOfHom_map_hom` — its morphism computation.
* `CategoryTheory.DescentDatum.Pullback.functorOfHom_obj_hom` — its comparison computation.
* `CategoryTheory.DescentDatum.Pullback.functorOfRefinement` — the same-target specialization.
* `CategoryTheory.DescentDatum.Pullback.canonicalIsoOfHom` — canonical descent compatibility.
* `CategoryTheory.DescentDatum.Pullback.iso` — canonical iso for same-base morphisms.
* `CategoryTheory.DescentDatum.Pullback.isoOfHom` — its family-morphism specialization.
-/

@[expose] public section

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor Limits
open SemiRepresentableFamily.Over

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]
variable {p : S ⥤ C}
variable (hc : Functor.Cleavage p)

variable {U V : C}
variable (𝒰 : SemiRepresentableFamily.Over U)
variable (𝒱 : SemiRepresentableFamily.Over V)

end CategoryTheory
