/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Comma.Pullback
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Comma

variable {B : Type u₁} {C : Type u₂} [Category.{v₁} B] [Category.{v₂} C]
variable [Limits.HasPullbacks C]

end CategoryTheory.Comma
