/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Objects.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Setoid-fibred inertia object computations

This leaf exposes the neutral based-category, total-category, and projection
readouts for bundled setoid-fibred inertia objects.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Setoids

open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Setoids.{u, v, w, vS} C}

end FiberedCategoryOver.Setoids

end CategoryTheory
