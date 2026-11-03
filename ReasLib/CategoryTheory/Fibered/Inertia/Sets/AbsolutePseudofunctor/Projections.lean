/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsolutePseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsolutePseudofunctor.Projections
public import ReasLib.CategoryTheory.Fibered.Setoids.FromSets

/-!
# Set-fibred inertia pseudofunctor projections

Compatibility with forgetting to based categories and to the essentially discrete setoid owner.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory.FiberedCategoryOver.Sets.Inertia

variable {C : Type u} [Category.{v} C]

end CategoryTheory.FiberedCategoryOver.Sets.Inertia
