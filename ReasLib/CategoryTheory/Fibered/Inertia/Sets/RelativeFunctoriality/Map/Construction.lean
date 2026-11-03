/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.ToInertia.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Set-fibred relative inertia map constructions

Bundled relative-to-absolute inertia and invertible-square maps. Their comparison and
total-category readouts live in the focused sibling modules.
-/
@[expose] public section
universe u v vS w
namespace CategoryTheory
open BasedCategory BasedFunctor
open scoped Bicategory
namespace FiberedCategoryOver.Sets.RelativeInertia
variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Sets.{u, v, w, vS} C}

end FiberedCategoryOver.Sets.RelativeInertia
end CategoryTheory
