/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Maps Between Chosen Binary Biproducts

This leaf exposes the morphism between two explicit binary-biproduct models that is the identity
on a common left summand and a specified morphism on the right summand.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Limits.BinaryBiproductData

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The morphism between chosen binary-biproduct models which is the identity on their common
left summand and is induced by f on their right summands. -/
def map {X Y Z : C} (source : BinaryBiproductData X Y) (target : BinaryBiproductData X Z)
    (f : Y ⟶ Z) :
    source.bicone.pt ⟶ target.bicone.pt :=
  target.isBilimit.isLimit.lift
    (BinaryFan.mk source.bicone.fst (source.bicone.snd ≫ f))

end CategoryTheory.Limits.BinaryBiproductData
