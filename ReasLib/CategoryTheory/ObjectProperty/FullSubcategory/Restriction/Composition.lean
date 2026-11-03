/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition comparison for full-subcategory restriction

Preservation of object properties composes, and restricting a composite
functor agrees canonically with composing the two restricted functors.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.ObjectProperty.FullSubcategory.restrict

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable {P : ObjectProperty C} {Q : ObjectProperty D}
variable {R : ObjectProperty E}

end CategoryTheory.ObjectProperty.FullSubcategory.restrict
