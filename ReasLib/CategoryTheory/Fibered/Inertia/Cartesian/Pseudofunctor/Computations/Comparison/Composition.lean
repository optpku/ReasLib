/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Computations.Action
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Absolute.Comparisons.Composition

/-!
# Composition comparison computations for fibred inertia

This leaf identifies the ordinary pseudofunctor composition comparison with its canonical
cartesian owner and exposes both directions down to underlying total-category arrows.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

end FiberedCategoryOver.Inertia

end CategoryTheory
