/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid.Basic

/-!
# Categories fibred in setoids

The intrinsic projection-level condition is fibredness in groupoids together with faithfulness.
It is equivalently expressed by thinness of every standard fiber.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor

/-- A category fibred in setoids over `C` is a category fibred in groupoids whose projection is
faithful. This intrinsic owner is independent of a chosen cleavage or discrete skeleton. -/
@[stacks 04SA]
class IsFibered.InSetoids (p : S ⥤ C) : Prop extends IsFibered.InGroupoids p, p.Faithful

attribute [stacks 04SA "setoid-fibration groupoid field"]
  Functor.IsFibered.InSetoids.toInGroupoids
attribute [stacks 04SA "setoid-fibration faithful field"]
  Functor.IsFibered.InSetoids.toFaithful

namespace IsFibered.InSetoids

end IsFibered.InSetoids

end Functor

end CategoryTheory
