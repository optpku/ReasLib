/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Shapes.SplitEqualizer
import StacksCheckRecall

@[expose] public section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {A B D : C} {f : A ⟶ B} {g₁ g₂ : B ⟶ D}
variable (equalizes : f ≫ g₁ = f ≫ g₂)

/- 35.4.2.1: for an equalizing diagram `A ⟶ B ⇉ D`, a splitting consists of maps
`h : B ⟶ A` and `i : D ⟶ B` satisfying the three displayed identities. -/

end CategoryTheory
