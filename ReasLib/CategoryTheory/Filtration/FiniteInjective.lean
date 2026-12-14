/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.Injective
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Filtered-Injective Objects

This module supplies the object property and full subcategory of finite filtered-injective
objects. Its canonical owner is `DecreasingFilteredObject.Finite.FilteredInjective`; the underlying
condition remains the general `DecreasingFilteredObject.IsFilteredInjective` predicate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory

namespace DecreasingFilteredObject.Finite.FilteredInjective

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  [HasCokernels C]

/-- The object property on finite filtered objects consisting of filtered-injective objects. -/
@[stacks 015P]
abbrev property (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] :
    ObjectProperty (DecreasingFilteredObject.Finite.category C) :=
  fun I => DecreasingFilteredObject.IsFilteredInjective I.obj

/-- The full subcategory of finite filtered objects that are filtered injective. -/
abbrev category (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] :=
  ObjectProperty.FullSubcategory (property C)

namespace category

end category

namespace property

end property

/-- The inclusion of finite filtered-injective objects into finite filtered objects. -/
abbrev inclusion (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] :
    category C ⥤ DecreasingFilteredObject.Finite.category C :=
  ObjectProperty.ι (property C)

/-- The forgetful functor from finite filtered-injective objects to the ambient category. -/
abbrev forget (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] : category C ⥤ C :=
  inclusion C ⋙ DecreasingFilteredObject.Finite.Forget.functor C

end DecreasingFilteredObject.Finite.FilteredInjective

end CategoryTheory
