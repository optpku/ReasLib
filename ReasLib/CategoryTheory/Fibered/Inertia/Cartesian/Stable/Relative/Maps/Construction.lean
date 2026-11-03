/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Relative.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stable cartesian relative-inertia maps

This file owns the forgetful map and identity section for relative inertia in the stable
universe. Computation formulas are provided by the companion leaf.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, max w vS, vS} C}

end FiberedCategoryOver.RelativeInertia

end CategoryTheory
