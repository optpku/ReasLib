/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsoluteTransformations.Maps
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsoluteTransformations.Maps

/-!
# Compatibility of setoid-fibred and groupoid-fibred inertia

The forgetful strict pseudofunctor from setoid-fibred to groupoid-fibred
categories preserves the absolute and relative inertia constructions.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Setoids

open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

variable {X Y :
  FiberedCategoryOver.Setoids.{u, v, w, vS} C}

end FiberedCategoryOver.Setoids

end CategoryTheory
