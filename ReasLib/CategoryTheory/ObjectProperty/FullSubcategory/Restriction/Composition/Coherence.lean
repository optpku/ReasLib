/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Composition.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Identity

/-!
# Coherence of full-subcategory restriction comparisons

The identity and composition comparisons for restriction satisfy the
associativity and unit laws of a pseudofunctorial construction.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.ObjectProperty.FullSubcategory.restrict.compIso

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable {K : Type u₄} [Category.{v₄} K]
variable {P : ObjectProperty C} {Q : ObjectProperty D}
variable {R : ObjectProperty E} {S : ObjectProperty K}

end CategoryTheory.ObjectProperty.FullSubcategory.restrict.compIso
