/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Absolute.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition comparison for cartesian absolute inertia

This leaf owns the fibred composition comparison and its based, component, and underlying-arrow
readouts. Identity comparison is provided by the sibling `Identity` leaf.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

namespace mapCompIso

end mapCompIso

end FiberedCategoryOver.Inertia

end CategoryTheory
