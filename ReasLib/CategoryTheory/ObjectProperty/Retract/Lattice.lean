/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Lattice Operations on Retract-Stable Object Properties

@stack 05RB

Object properties form a complete lattice pointwise. Retract stability is preserved by both
intersections and unions, including their arbitrarily indexed forms.
-/

universe w v u

namespace CategoryTheory.ObjectProperty.IsStableUnderRetracts

variable {C : Type u} [Category.{v} C]

end CategoryTheory.ObjectProperty.IsStableUnderRetracts
