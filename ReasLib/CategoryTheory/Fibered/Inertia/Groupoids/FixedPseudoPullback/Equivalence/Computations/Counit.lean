/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.Equivalence.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Counit.Computations
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso

/-!
# Counit computations for the groupoid-fibred relative-inertia equivalence

This leaf exposes the counit and its base, first, and second projections.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Groupoids.RelativeInertia

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {X Y :
  FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C}

end FiberedCategoryOver.Groupoids.RelativeInertia
end CategoryTheory
