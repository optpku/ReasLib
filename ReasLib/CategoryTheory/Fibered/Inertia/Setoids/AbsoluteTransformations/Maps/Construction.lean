/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Equivalence.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Objects.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Setoid-fibred inertia transformation constructions

The owner definitions for forgetting, the identity section, and the objectwise equivalence.
-/

@[expose] public section
universe u v vS w
namespace CategoryTheory
open BasedCategory BasedFunctor
namespace FiberedCategoryOver.Setoids
open scoped Bicategory
variable {C : Type u} [Category.{v} C]
namespace Inertia
variable {X Y : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C}

end Inertia
end FiberedCategoryOver.Setoids
end CategoryTheory
