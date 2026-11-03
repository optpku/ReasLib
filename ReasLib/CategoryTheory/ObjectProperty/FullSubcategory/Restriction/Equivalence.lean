/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences restricted to full subcategories

An ambient equivalence restricts to an equivalence when the target object property pulls back
to the source object property.  This is the proposition-level bridge from the canonical
`restrict` functor to `Equivalence.congrFullSubcategory`.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty.FullSubcategory.restrict

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {P : ObjectProperty C} {Q : ObjectProperty D}

end CategoryTheory.ObjectProperty.FullSubcategory.restrict
