/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Structure
public import ReasLib.CategoryTheory.DisplayedCategory.Transport
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Total categories of displayed categories

This file assembles the dependent objects and displayed morphisms of a
`DisplayedCategory` into an ordinary category.  The projection and the bridge to
`BasedCategory` are kept here so that downstream constructions can use the existing
over-a-base API without unfolding dependent transports.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

namespace DisplayedCategory

/-- The total category of a displayed category.  An object consists of a base object and a
displayed object over it. -/
@[stacks 015N "total category of a displayed category"]
structure Total (D : DisplayedCategory C) where
  /-- The base object of a total object. -/
  base : C
  /-- The displayed object over `base`. -/
  obj : D.obj base

namespace Total

/-- A morphism in the total category consists of a base morphism and a displayed morphism over it.
-/
@[stacks 015N "morphisms in the total category of a displayed category"]
structure Hom (D : DisplayedCategory C) (X Y : Total D) where
  /-- The underlying morphism in the base category. -/
  base : X.base ⟶ Y.base
  /-- The displayed morphism lying over `base`. -/
  displayed : D.Hom base X.obj Y.obj

/-- The displayed component of a total morphism, exposed under the conventional `map` view.

This projection belongs to the total-category owner itself, so clients importing only the basic
total category do not need to depend on the transport leaf. -/
@[stacks 015N "displayed map view of a total morphism"]
abbrev Hom.map {D : DisplayedCategory C} {X Y : Total D} (f : Hom D X Y) := f.displayed

/-- The identity morphism in the total category. -/
def id (D : DisplayedCategory C) (X : Total D) : Hom D X X where
  base := 𝟙 X.base
  displayed := D.id X.obj

/-- Composition of total morphisms. -/
def comp {D : DisplayedCategory C} {X Y Z : Total D}
    (f : Hom D X Y) (g : Hom D Y Z) : Hom D X Z where
  base := f.base ≫ g.base
  displayed := D.comp f.displayed g.displayed

end Total

end DisplayedCategory

end CategoryTheory
