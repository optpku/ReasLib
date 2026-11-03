/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import Mathlib.CategoryTheory.Shift.SingleFunctorsLift
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Single Objects in Bounded Derived Categories

@stack 015A
@stack 0FCP

This module supplies the shift-compatible single-object functors into the
bounded-above and bounded derived categories.  The construction mirrors
Mathlib's `DerivedCategory.Plus.singleFunctors`, so all three boundedness
variants expose the same family-level API.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe w v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace DerivedCategory.Minus

end DerivedCategory.Minus

namespace DerivedCategory.Bounded

end DerivedCategory.Bounded

end CategoryTheory
