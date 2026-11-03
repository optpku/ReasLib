/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Map.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Groupoid-fibred relative inertia map computations

Total-functor, object, automorphism, and morphism readouts for the bundled maps.
-/

@[expose] public section
universe u v vS w
namespace CategoryTheory
open BasedCategory BasedFunctor
namespace FiberedCategoryOver.Groupoids
open scoped Bicategory
variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}
namespace RelativeInertia

end RelativeInertia
end FiberedCategoryOver.Groupoids
end CategoryTheory
