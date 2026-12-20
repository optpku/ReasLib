/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Nested full subcategories

If object properties `P` and `Q` on a category `C` satisfy `P ≤ Q`, every object
satisfying `P` also satisfies `Q`. The full subcategory of `C` on `P` can thus be
viewed as the full subcategory of `Q.FullSubcategory` on the inverse image of `P`
along the inclusion into `C`.

`flattenFunctor` forgets the intermediate membership in `Q`, and `nestedFunctor`
uses `P ≤ Q` to restore it. The components of the unit and counit are induced by
identity isomorphisms on the underlying objects of `C`.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C]

/-- Flatten a full subcategory cut out inside a larger full subcategory. -/
def flattenFunctor (P Q : ObjectProperty C) (_ : P ≤ Q) :
    (P.inverseImage Q.ι).FullSubcategory ⥤ P.FullSubcategory :=
  P.lift ((P.inverseImage Q.ι).ι ⋙ Q.ι) (fun X ↦ X.property)

/-- Regard an object of a smaller full subcategory as an object of the corresponding
nested full subcategory. -/
def nestedFunctor (P Q : ObjectProperty C) (h : P ≤ Q) :
    P.FullSubcategory ⥤ (P.inverseImage Q.ι).FullSubcategory :=
  (P.inverseImage Q.ι).lift (Q.lift P.ι (fun X ↦ h X.obj X.property))
    (fun X ↦ X.property)

/-- Component of the unit for flattening a nested full subcategory. -/
def nestedUnitApp (P Q : ObjectProperty C) (h : P ≤ Q)
    (X : (P.inverseImage Q.ι).FullSubcategory) :
    X ≅ (flattenFunctor P Q h ⋙ nestedFunctor P Q h).obj X :=
  (P.inverseImage Q.ι).isoMk (Q.isoMk (Iso.refl X.obj.obj))

/-- Component of the counit for flattening a nested full subcategory. -/
def nestedCounitApp (P Q : ObjectProperty C) (h : P ≤ Q)
    (X : P.FullSubcategory) :
    (nestedFunctor P Q h ⋙ flattenFunctor P Q h).obj X ≅ X :=
  P.isoMk (Iso.refl X.obj)

end CategoryTheory.ObjectProperty
