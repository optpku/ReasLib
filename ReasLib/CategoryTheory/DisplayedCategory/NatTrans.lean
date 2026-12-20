/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Functor

/-!
# Natural transformations of displayed functors

Displayed natural transformations retain the base natural transformation explicitly.  Their
components may therefore lie over non-identity base arrows, while totalization produces the
ordinary natural transformation between total-category functors.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u'

set_option linter.checkUnivs false in
/-- A natural transformation between displayed functors over a base natural transformation. -/
structure DisplayedNatTrans
    {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {D : DisplayedCategory C} {E : DisplayedCategory C'}
    {F G : C ⥤ C'} (Φ : DisplayedFunctor D E F) (Ψ : DisplayedFunctor D E G)
    (α : F ⟶ G) where
  /-- The displayed component over each base natural-transformation component. -/
  app : {X : C} → (x : D.obj X) →
    E.Hom (α.app X) (Φ.obj x) (Ψ.obj x)
  /-- Naturality of the displayed components, transported along base naturality. -/
  naturality : ∀ {X Y : C} {f : X ⟶ Y} {x : D.obj X} {y : D.obj Y}
    (φ : D.Hom f x y),
    DisplayedCategory.Hom.cast E (α.naturality f)
      (E.comp (Φ.map φ) (app y)) =
        E.comp (app x) (Ψ.map φ)

namespace DisplayedNatTrans

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'}
variable {F G H : C ⥤ C'}
variable {Φ : DisplayedFunctor D E F} {Ψ : DisplayedFunctor D E G}
variable {Χ : DisplayedFunctor D E H} {α : F ⟶ G} {β : G ⟶ H}

/-- Reindex a displayed natural transformation along an equality of its base transformations. -/
def reindex {α β : F ⟶ G} (h : α = β)
    (η : DisplayedNatTrans Φ Ψ α) : DisplayedNatTrans Φ Ψ β := h ▸ η

end DisplayedNatTrans

end CategoryTheory
