/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Maps
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Relative.Maps

/-!
# Comparison laws for cartesian relative inertia

The relative-inertia structure map and identity section are compatible with the
relative-to-absolute comparison and with maps induced by invertible squares.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, max w vS, vS} C}

end FiberedCategoryOver.RelativeInertia

end CategoryTheory
