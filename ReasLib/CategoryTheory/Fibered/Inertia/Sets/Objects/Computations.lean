/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Objects.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Set-fibred inertia object computations

This leaf exposes the neutral based-category, total-category, and projection
readouts for bundled set-fibred inertia objects.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Sets

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Sets.{u, v, w, vS} C}

end FiberedCategoryOver.Sets

end CategoryTheory
