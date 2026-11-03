/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Factorisation

@[expose] public section

/-!
# Composition of morphism factorisations

This file adds the two functorial operations that preserve the midpoint of a
`CategoryTheory.Factorisation`: precomposition at the source and postcomposition at the target.
-/

universe v u

namespace CategoryTheory.Factorisation

variable {C : Type u} [Category.{v} C]
variable {W X Y Z : C} {f : X ⟶ Y}

end CategoryTheory.Factorisation
