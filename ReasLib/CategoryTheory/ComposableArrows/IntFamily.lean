/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.IntFamily
public import Mathlib.CategoryTheory.ComposableArrows.Basic

@[expose] public section

/-!
# Integer-Indexed Views of Finite Composable Rows

This leaf equips a finite row with its reversed integer-indexed extension by
zero. It is independent of complexes and triangulated structure.
-/

universe v u

namespace CategoryTheory.ComposableArrows

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D]
variable {n : ℕ}

/-- Stacks 0DW1: the reversed integer-indexed extension by zero of a finite row. -/
@[stacks 0DW1]
noncomputable def intFamily (X : ComposableArrows D n) : ℤ → D :=
  CategoryTheory.IntFamily.reverseOfFin X.obj

end CategoryTheory.ComposableArrows
