/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.OneCell

/-!
# `2`-cells of setoid-fibred categories

Underlying based and total natural transformations, together with their reconstruction API.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open BasedFunctor
open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Setoids

variable {X Y : FiberedCategoryOver.Setoids C}

/-- The underlying based natural transformation of a `2`-morphism between morphisms of
setoid-fibred categories. -/
abbrev toBasedNatTrans {F G : X ⟶ Y} (eta : F ⟶ G) :
    toBasedFunctor F ⟶ toBasedFunctor G :=
  eta.hom

/-- Build a `2`-morphism of setoid-fibred morphisms from a based natural transformation. -/
def ofBasedNatTrans {F G : X ⟶ Y}
    (eta : toBasedFunctor F ⟶ toBasedFunctor G) : F ⟶ G :=
  Bicategory.InducedBicategory.mkHom₂ eta

/-- The ordinary natural transformation on total categories underlying a `2`-morphism of
setoid-fibred morphisms. -/
abbrev toNatTrans {F G : X ⟶ Y} (eta : F ⟶ G) :
    toFunctor F ⟶ toFunctor G :=
  (toBasedNatTrans eta).toNatTrans

variable {F G : X ⟶ Y}

/- Proof strategy: apply `BasedNatTrans.over_id` to `τ.hom`; its endpoint transports are exactly
the stored projection equations of `toBasedFunctor F` and `toBasedFunctor G`. -/

end FiberedCategoryOver.Setoids

end CategoryTheory
