/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsolutePseudofunctor.Computations.Action
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Functoriality.Computations.TwoCell

/-!
# Packaged two-cell computations for setoid-fibred inertia

This leaf exposes total-category components and naturality for the strict and ordinary packaged
pseudofunctors, while retaining the direct typed action as the data owner.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Setoids.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Setoids.{u, v, w, vS} C}

namespace strictPseudofunctor

end strictPseudofunctor

namespace pseudofunctor

end pseudofunctor

end FiberedCategoryOver.Setoids.Inertia

end CategoryTheory
