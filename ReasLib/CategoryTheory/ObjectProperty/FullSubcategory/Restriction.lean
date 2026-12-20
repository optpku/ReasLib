/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restricting functors to full subcategories

A functor carrying one object property into another restricts canonically to
the corresponding full subcategories.  This file owns the restriction data
and the inclusion-level computation API.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {P : ObjectProperty C} {Q : ObjectProperty D}

/-- Restrict a functor to full subcategories selected by object properties
when it carries every source object satisfying `P` to an object satisfying
`Q`. -/
@[stacks 001D "restriction of a functor to full subcategories"]
def restrict (F : C ⥤ D) (hF : P ≤ Q.inverseImage F) :
    P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F) (fun X => hF X.obj X.property)

namespace restrict

/-- Forgetting a restricted functor recovers the ambient functor after the
source inclusion. -/
@[stacks 001D "inclusion comparison for a restricted functor"]
def compιIso (F : C ⥤ D) (hF : P ≤ Q.inverseImage F) :
    restrict F hF ⋙ Q.ι ≅ P.ι ⋙ F :=
  Q.liftCompιIso (P.ι ⋙ F) (fun X => hF X.obj X.property)

end restrict

end CategoryTheory.ObjectProperty.FullSubcategory
