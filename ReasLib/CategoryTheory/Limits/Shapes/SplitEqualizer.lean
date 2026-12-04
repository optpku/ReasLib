/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer

/-!
# Split equalizers and coequalizers

This module re-exports split equalizers and split coequalizers from Mathlib.
The splitting data give the corresponding limit and colimit universal
properties, and every functor preserves these splittings.
-/

@[expose] public section

universe v u

namespace CategoryTheory.IsSplitEqualizer

variable {C : Type u} [Category.{v} C]
variable {A B D : C} {f : A ⟶ B} {g₁ g₂ : B ⟶ D}

end CategoryTheory.IsSplitEqualizer
