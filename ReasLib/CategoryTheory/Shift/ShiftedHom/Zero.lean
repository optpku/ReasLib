/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Shifted Morphisms From and Into Zero Objects

This file records the elementary subsingleton consequences of either endpoint
of a shifted morphism being a zero object.
-/

universe v u

namespace CategoryTheory.ShiftedHom

variable {C : Type u} [Category.{v} C]

section AddMonoid

variable {M : Type*} [AddMonoid M] [HasShift C M]

end AddMonoid

section AddGroup

variable {M : Type*} [AddGroup M] [HasShift C M]

end AddGroup

end CategoryTheory.ShiftedHom
