/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Localization.HomEquiv
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Formal inverses and arrow representatives

For a localization functor `L` at a morphism property `W`, `formalInverse`
transports the formal reverse of a morphism in `W` from the canonical
localization to the target of `L`. It represents the inverse of the image of
that morphism.

For any functor that is essentially surjective on arrow categories,
`arrowRepresentative` chooses a source arrow for a given target morphism,
and `arrowRepresentativeIso` identifies its image with that morphism by an
isomorphism in the target arrow category.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Localization

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]

/-- The reverse edge of a morphism inverted by a localization, transported to that localization. -/
def formalInverse {X Y : C} (f : X ⟶ Y) (hf : W f) : L.obj Y ⟶ L.obj X :=
  homEquiv W W.Q L (Construction.wInv f hf)

omit [L.IsLocalization W] in
/-- An arrow representing a specified target morphism under an essentially surjective arrow functor. -/
def arrowRepresentative (L : C ⥤ D) [L.mapArrow.EssSurj] {X Y : D} (f : X ⟶ Y) :
    Arrow C :=
  L.mapArrow.objPreimage (Arrow.mk f)

omit [L.IsLocalization W] in
/-- The arrow presentation identifies the representative with the specified target morphism. -/
def arrowRepresentativeIso (L : C ⥤ D) [L.mapArrow.EssSurj] {X Y : D} (f : X ⟶ Y) :
    L.mapArrow.obj (arrowRepresentative L f) ≅ Arrow.mk f :=
  L.mapArrow.objObjPreimageIso (Arrow.mk f)

end CategoryTheory.Localization

