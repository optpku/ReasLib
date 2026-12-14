/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Projective
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.FiniteBiproduct
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Finite Filtered-Projective Objects

This module supplies the object property and full additive subcategory of finite
filtered-projective objects. Its canonical owner is `DecreasingFilteredObject.Finite.FilteredProjective`;
the underlying condition remains the general `DecreasingFilteredObject.IsFilteredProjective` predicate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory

namespace DecreasingFilteredObject.Finite.FilteredProjective

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  [HasCokernels C]

/-- The object property on finite filtered objects consisting of filtered-projective objects. -/
abbrev property (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] :
    ObjectProperty (DecreasingFilteredObject.Finite.category C) :=
  fun I => DecreasingFilteredObject.IsFilteredProjective I.obj

/-- Membership in the finite filtered-projective object property is filtered-projectivity of the
underlying filtered object. -/
theorem property_iff (I : DecreasingFilteredObject.Finite.category C) :
    property C I ↔ DecreasingFilteredObject.IsFilteredProjective I.obj := Iff.rfl

/-- The full subcategory of finite filtered objects that are filtered projective. -/
abbrev category (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] :=
  ObjectProperty.FullSubcategory (property C)

namespace category

/-- An object of the filtered-projective full subcategory has its canonical filtered-projective
instance. -/
instance isFilteredProjective (I : category C) : DecreasingFilteredObject.IsFilteredProjective I.obj.obj :=
  I.property

end category

namespace property

end property

/-- The inclusion of finite filtered-projective objects into finite filtered objects. -/
abbrev inclusion (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] :
    category C ⥤ DecreasingFilteredObject.Finite.category C :=
  ObjectProperty.ι (property C)

/-- The forgetful functor from finite filtered-projective objects to the ambient category. -/
abbrev forget (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] : category C ⥤ C :=
  inclusion C ⋙ DecreasingFilteredObject.Finite.Forget.functor C

/-- Objectwise computation for the filtered-projective forgetful functor. -/
@[simp]
theorem forget_obj (I : category C) :
    (forget C).obj I = I.obj.obj.obj := rfl

/-- Morphismwise computation for the filtered-projective forgetful functor. -/
@[simp]
theorem forget_map {I J : category C} (f : I ⟶ J) :
    (forget C).map f = f.hom.hom.hom := rfl

section

variable {C : Type u} [_root_.CategoryTheory.Category.{v} C] [Abelian C]

namespace property

end property

namespace category

end category

end

end DecreasingFilteredObject.Finite.FilteredProjective

end CategoryTheory
