/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Total
public import ReasLib.CategoryTheory.DisplayedCategory.Transport

/-!
# Intrinsic fibers of displayed categories

The intrinsic fiber over `X` keeps exactly the displayed objects over `X` and the displayed
morphisms over `𝟙 X`.  The comparison with Mathlib's strict `Functor.Fiber` lives in the separate
`Fiber/Comparison` leaf.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

namespace DisplayedCategory

/-- The intrinsic fiber of a displayed category over a base object.

This is a named type owner rather than an abbreviation, so its canonical category instance does
not become an instance on the underlying displayed-object type.  It remains definitionally equal
to `D.obj X`, preserving the direct displayed-object API. -/
def Fiber (D : DisplayedCategory C) (X : C) := D.obj X

namespace Fiber

/-- The identity morphism in the intrinsic displayed fiber. -/
def id (D : DisplayedCategory C) (X : C) (x : Fiber D X) :
    D.Hom (𝟙 X) x x :=
  D.id x

/-- Composition in the intrinsic displayed fiber, transported from
`𝟙 X ≫ 𝟙 X` to `𝟙 X`. -/
def comp {D : DisplayedCategory C} {X : C} {x y z : Fiber D X}
    (f : D.Hom (𝟙 X) x y) (g : D.Hom (𝟙 X) y z) : D.Hom (𝟙 X) x z :=
  DisplayedCategory.Hom.cast D (Category.comp_id (𝟙 X)) (D.comp f g)

end Fiber

end DisplayedCategory

end CategoryTheory
