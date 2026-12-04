/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Equivalence.Construction

/-!
# Counit of the inertia equivalence for categories fibred in setoids

This module re-exports the construction module for inertia equivalences of categories fibred in
setoids. Its exports include the section of the inertia forgetful functor, equivalences for
categories fibred in setoids, and the bicategorical equivalence calculus.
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
