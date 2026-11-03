/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict laws for horizontal composition of natural transformations

Horizontal composition in `Cat` is strictly associative, and identity transformations on
identity functors are strict units.
-/

@[expose] public section

universe vA uA vB uB vC uC vD uD

namespace CategoryTheory

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

end CategoryTheory
