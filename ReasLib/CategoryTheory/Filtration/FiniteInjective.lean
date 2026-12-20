/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.Injective
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Filtered-Injective Objects

This module supplies the object property and full subcategory of finite filtered-injective
objects. Its canonical owner is `FilteredObject.Finite.FilteredInjective`; the underlying
condition remains the general `FilteredObject.IsFilteredInjective` predicate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory

namespace FilteredObject.Finite.FilteredInjective

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  [HasCokernels C]

/-- The object property on finite filtered objects consisting of filtered-injective objects. -/
@[stacks 015P]
abbrev property (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] :
    ObjectProperty (FilteredObject.Finite C ℤᵒᵖ) :=
  fun I => FilteredObject.IsFilteredInjective I.obj

/-- The full subcategory of finite filtered objects that are filtered injective. -/
abbrev category (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] :=
  ObjectProperty.FullSubcategory (property C)

/-- The inclusion of finite filtered-injective objects into finite filtered objects. -/
abbrev inclusion (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] :
    category C ⥤ FilteredObject.Finite C ℤᵒᵖ :=
  ObjectProperty.ι (property C)

/-- The forgetful functor from finite filtered-injective objects to the ambient category. -/
abbrev forget (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] : category C ⥤ C :=
  inclusion C ⋙ FilteredObject.Finite.forget C ℤᵒᵖ

end FilteredObject.Finite.FilteredInjective

end CategoryTheory
