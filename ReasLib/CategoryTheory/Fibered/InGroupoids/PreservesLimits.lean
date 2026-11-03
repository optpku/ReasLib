/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Limit preservation between categories fibred in groupoids

Based functors between categories fibred in groupoids preserve pullbacks.
Faithful based functors between such categories also preserve equalizers.
-/

@[expose] public section

universe u v uX vX uY vY

namespace CategoryTheory.BasedFunctor

open Limits
open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}

end CategoryTheory.BasedFunctor
