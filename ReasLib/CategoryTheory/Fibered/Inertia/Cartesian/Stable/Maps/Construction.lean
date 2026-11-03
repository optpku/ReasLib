/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Detection.Absolute
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stable-universe cartesian inertia maps

This file owns the canonical forgetful map and identity section in the universe-stable
cartesian setting. Their computations and naturality laws are layered separately.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]

variable {X Y : FiberedCategoryOver.{u, v, max w vS, vS} C}

end FiberedCategoryOver.Inertia

end CategoryTheory
