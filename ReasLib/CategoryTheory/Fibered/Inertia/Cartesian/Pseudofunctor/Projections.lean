/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Construction

/-!
# Fibred-inertia pseudofunctor projections

Owner-level compatibility of strict and ordinary fibred inertia with the canonical forgetful
pseudofunctor.  Local action formulas are owned by `map` and `map₂`.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]

end FiberedCategoryOver.Inertia

end CategoryTheory
