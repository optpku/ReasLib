/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Structure

/-!
# Endpoint transport for displayed morphisms

This leaf owns transport of a displayed morphism when its base arrow is fixed and only its
displayed source and target are reindexed.  It is separate from base-arrow transport so callers
can import exactly the dependent equality API they need.
-/

@[expose] public section

universe v u w₁ w₂

namespace CategoryTheory.DisplayedCategory

variable {C : Type u} [Category.{v} C]
variable (D : DisplayedCategory C)

namespace Hom

/-- Transport a displayed morphism along equalities of its displayed endpoints. -/
def cast_obj {X Y : C} {f : X ⟶ Y} {x x' : D.obj X} {y y' : D.obj Y}
    (hx : x = x') (hy : y = y') (φ : D.Hom f x y) : D.Hom f x' y' :=
  hy ▸ hx ▸ φ

end Hom

end CategoryTheory.DisplayedCategory
