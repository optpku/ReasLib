/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Relative.Maps.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Relative.Computations

/-!
# Computations for stable cartesian relative-inertia maps

This leaf exposes based and total projections together with object, automorphism, and arrow
formulas for the relative-inertia forgetful map and identity section.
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
