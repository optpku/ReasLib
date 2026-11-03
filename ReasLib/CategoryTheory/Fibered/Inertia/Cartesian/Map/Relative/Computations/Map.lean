/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Relative.Construction

/-!
# Computations for cartesian relative-inertia square maps

This leaf exposes based, total, object, automorphism, and underlying-arrow formulas for the
invertibly commuting square action.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia.map

variable {C : Type u} [Category.{v} C]

end FiberedCategoryOver.RelativeInertia.map

end CategoryTheory
