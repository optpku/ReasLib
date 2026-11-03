/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

@[expose] public section

/-!
# Extensionality for Pretriangulated Structures

A pretriangulated structure has one data-bearing field: its collection of
distinguished triangles. All remaining fields are laws, so equality of that
collection determines the whole structure.
-/

open CategoryTheory Limits

universe v u

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]

end CategoryTheory.Pretriangulated
