/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Lifts

/-!
# Induced maps on lift objects and lift classes

A based functor `Φ : X ⥤ᵇ Y` sends a lift of `x` along `f` to a lift of
`Φ(x)` along the same base arrow, by applying the underlying functor to the
total morphism. This induces a map on isomorphism classes of lifts.
-/

@[expose] public section

open CategoryTheory
open Functor Fiber BasedFunctor
open scoped Bicategory

universe u v uX vX uY vY

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}

namespace CategoryTheory.Functor

namespace ObjectLift

end ObjectLift

end CategoryTheory.Functor
