/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Positive

/-!
# Inverse systems indexed by positive natural numbers

This module re-exports inverse systems in a category indexed by `OrderDual ℕ+`. For `i ≤ j`,
the transition morphism goes from stage `j` to stage `i`. The exported API includes stage
objects, maps between successive stages, and transitions indexed by a shift in natural-number
degree.
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.PNatInverseSystem

namespace LinearHom

variable {C : Type u} [Category.{v} C] {A B : PNatInverseSystem C}

end LinearHom

end CategoryTheory.PNatInverseSystem
