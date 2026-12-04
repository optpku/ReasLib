/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Equivalence.Construction

/-!
# The unit of the inertia equivalence for setoid fibres

This module re-exports the inertia equivalence constructions for categories fibred in setoids.
A fibrewise automorphism in a setoid fibre is the identity, so the unit of the forgetful
equivalence compares an inertia object with the one obtained by forgetting its automorphism
and then equipping the underlying object with the identity.
-/


@[expose] public section

universe u v vS w uY vY

namespace CategoryTheory
open BasedCategory BasedFunctor
open scoped Bicategory
namespace BasedCategory.RelativeInertia.forget

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vS, max w vS} C} {Y : BasedCategory.{vY, uY} C}

end BasedCategory.RelativeInertia.forget
end CategoryTheory
