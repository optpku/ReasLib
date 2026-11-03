/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicCycle.Dimension
import stacks_project.Chap42.Situation_42_7_1
import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

open AlgebraicGeometry

universe u

section

variable {S X : Scheme.{u}} (f : X ⟶ S)
variable [UniversallyCatenary S] [LocallyOfFiniteType f]
variable (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)

#check (AlgebraicCycle X ℤ : Type u)

/- Definition 42.8.1: The group of `k`-cycles on `X` consists of cycles supported at points
where the relative dimension function induced by `f` and `δ` equals `k`. -/

end
