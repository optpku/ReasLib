/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsoluteTransformations.Maps.Construction

/-!
# Inertia maps for categories fibred in setoids

This module re-exports the constructions for forgetting the automorphism of an inertia object
and for equipping an object with its identity automorphism. It also exposes the objectwise
equivalence between a category fibred in setoids and its inertia.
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
