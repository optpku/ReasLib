/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Supremum
public import ReasLib.CategoryTheory.Pretriangulated.Extension.Interval

@[expose] public section

/-!
# Suprema of Extension Constructions

This leaf records when extension products commute with a supremum. Generic
colimit, finite-coproduct, and retract-closure formulas are owned by
`ReasLib.CategoryTheory.ObjectProperty.Supremum`.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.ObjectProperty

section

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]
variable {ι : Sort*}

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {ι : Sort*}

end

end CategoryTheory.ObjectProperty
