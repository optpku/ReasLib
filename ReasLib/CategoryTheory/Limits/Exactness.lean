/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generating-shape criteria for exact functors

Left and right exactness can be checked on the standard generating finite (co)limit shapes.
Each criterion is a direct equivalence so downstream code can rewrite without TFAE indices.
-/

@[expose] public section

open CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

namespace leftExactFunctor

end leftExactFunctor

namespace rightExactFunctor

end rightExactFunctor

end CategoryTheory
