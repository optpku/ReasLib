/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ComposableArrows.IntFamily
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Vanishing
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Stages.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Integer-Indexed Views of Finite Rows

Finite rows and finite Postnikov systems are viewed here as integer-indexed
families in reverse order, extended by the zero object outside their support.
This is the bridge used by generic shifted-Hom vanishing APIs.
-/

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory

namespace PostnikovSystem

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]
variable {n : ℕ} {X : ComposableArrows D n}

/-- Stacks 0DW1: the reversed integer-indexed extension by zero of the auxiliary objects of a
finite Postnikov system. -/
@[stacks 0DW1]
noncomputable def intFamily (P : PostnikovSystem X) : ℤ → D :=
  IntFamily.reverseOfFin P.Y

end

end PostnikovSystem

end CategoryTheory
