/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq

/-!
# Commutative squares

This module re-exports Mathlib's predicate `CommSq`, which asserts that the two composites
around a square agree. The exported API composes squares horizontally and vertically, maps
them along functors, and describes diagonal lifts that make both triangles commute.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]
variable {W X Y Z : C}

end CategoryTheory
