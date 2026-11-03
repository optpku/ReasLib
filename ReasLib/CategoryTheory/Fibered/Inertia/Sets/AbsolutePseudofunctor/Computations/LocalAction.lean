/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsolutePseudofunctor.Computations.Action

/-!
# Local-hom computations for set-fibred inertia

This leaf exposes the strict and ordinary packaged local-hom actions at the
total-category level.  The direct typed `map₂` action remains the data owner.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Sets.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Sets.{u, v, w, vS} C}

namespace strictPseudofunctor

end strictPseudofunctor

namespace pseudofunctor

end pseudofunctor

end FiberedCategoryOver.Sets.Inertia

end CategoryTheory
