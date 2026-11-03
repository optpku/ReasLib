/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.CategoryTheory.Cofibered.Fiber

/-!
# Mixed fibre squares of a based functor and chosen pushforwards

A based functor `φ : X ⥤ᵇ Y` and chosen pushforwards along `f : B ⟶ A` determine a
2-commutative square of fibre categories. The induced comparison lands in the
categorical pullback `(φ.fiberFunctor A) ⊡ (pushforwardFiberFunctor Y.p χY f)`.
-/

@[expose] public section

open CategoryTheory Category Limits CategoricalPullback Opposite Functor
open scoped CategoricalPullback BasedFunctor

universe u v uX vX uY vY

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable [Functor.IsFibered.InGroupoids X.p.op] [Functor.IsFibered.InGroupoids Y.p.op]

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor

