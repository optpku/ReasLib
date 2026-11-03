/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Full faithfulness criteria for adjunctions

This module collects cancellation through an adjunction and the standard unit/counit
characterizations of full faithfulness.
-/

@[expose] public section

universe vC uC vD uD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {L : C ⥤ D} {R : D ⥤ C}

namespace FullyFaithful

end FullyFaithful

end CategoryTheory.Adjunction
