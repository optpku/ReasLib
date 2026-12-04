/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsoluteTransformations.Maps.Construction

/-!
# Computations for maps of set-fibred inertia

This module re-exports the construction interface for the forgetful map from
inertia to the original set-fibred category, the section that assigns the
identity automorphism, and the objectwise equivalence. The namespaces for
computations with the forgetful map and the identity section are currently empty.
-/

@[expose] public section
universe u v vS w
namespace CategoryTheory
open BasedCategory BasedFunctor
open scoped Bicategory
namespace FiberedCategoryOver.Sets.Inertia
variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
namespace forget

end forget
namespace identitySection

end identitySection

end FiberedCategoryOver.Sets.Inertia
end CategoryTheory
