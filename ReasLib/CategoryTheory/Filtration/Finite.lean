/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Category
public import ReasLib.CategoryTheory.Filtration.Exhaustive

/-!
# Finite Filtered Objects

This module packages the full subcategory of filtered objects whose filtrations have a top and a
bottom stage.  It is independent of any particular application of finite filtrations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory

namespace IndexedFiltration

variable {C : Type u} [Category.{v} C] [HasZeroObject C]
variable {I : Type*} [Preorder I] {A : C}

end IndexedFiltration

namespace DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C]

/-- A filtered object has a finite filtration when some stage is the whole object and some stage
is zero. -/
def IsFinite (I : DecreasingFilteredObject C) : Prop :=
  IndexedFiltration.IsFinite I.filtration

end DecreasingFilteredObject

namespace DecreasingFilteredObject.Finite

/-- The category of finite filtered objects in `C`. -/
@[stacks 05RY]
abbrev category (C : Type u) [Category.{v} C] [HasZeroObject C] :=
  ObjectProperty.FullSubcategory
    (DecreasingFilteredObject.IsFinite : ObjectProperty (DecreasingFilteredObject C))

/-- The canonical notation for the full subcategory of finite filtered objects. -/
scoped notation "Filᶠ(" C ")" => DecreasingFilteredObject.Finite.category C

/-- The inclusion of finite filtered objects into all filtered objects. -/
abbrev inclusion (C : Type u) [Category.{v} C] [HasZeroObject C] :
    category C ⥤ DecreasingFilteredObject C :=
  ObjectProperty.ι (DecreasingFilteredObject.IsFinite : ObjectProperty (DecreasingFilteredObject C))

namespace Forget

/-- The restriction of the filtered-object forgetful functor to the full subcategory of
finite filtered objects, obtained by composing with the inclusion. -/

@[stacks 05RZ "finite filtered forgetful functor"]
abbrev functor (C : Type u) [Category.{v} C] [HasZeroObject C] :
    category C ⥤ C :=
  inclusion C ⋙ DecreasingFilteredObject.forget

/-! The restricted forgetful functor sends each finite filtered object to its underlying ambient
object and each filtration-preserving morphism to its underlying ambient morphism. -/

end Forget

end DecreasingFilteredObject.Finite

end CategoryTheory
