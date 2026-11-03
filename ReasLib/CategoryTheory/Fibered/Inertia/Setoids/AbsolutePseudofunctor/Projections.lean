/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Construction

/-!
# Setoid-fibred inertia pseudofunctor projections

Owner-level compatibility of strict and ordinary setoid-fibred inertia with the canonical
forgetful pseudofunctor.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory.FiberedCategoryOver.Setoids.Inertia

variable {C : Type u} [Category.{v} C]

end CategoryTheory.FiberedCategoryOver.Setoids.Inertia
