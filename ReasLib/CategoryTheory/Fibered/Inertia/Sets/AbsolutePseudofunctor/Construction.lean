/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Closure.Object
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Pseudofunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Set-fibred inertia pseudofunctor construction

The universe-changing strict restriction of neutral based inertia to categories fibred in sets.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory.FiberedCategoryOver.Sets.Inertia

variable {C : Type u} [Category.{v} C]

end CategoryTheory.FiberedCategoryOver.Sets.Inertia
