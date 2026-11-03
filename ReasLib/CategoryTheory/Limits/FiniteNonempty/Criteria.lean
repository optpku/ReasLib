/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Products
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.CrossRefAttribute

/-!
# Criteria for finite nonempty limits and colimits

This leaf characterizes finite nonempty limits using binary products and connected-limit shapes,
and records the dual coproduct criteria.  Explicit finite nonempty product constructions live in
`FiniteNonempty.Products`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Limits

open CategoryTheory

variable (C : Type u) [Category.{v} C]

namespace HasFiniteNonemptyLimits

namespace BinaryProducts

end BinaryProducts

end HasFiniteNonemptyLimits

namespace HasFiniteNonemptyColimits

namespace BinaryCoproducts

end BinaryCoproducts

end HasFiniteNonemptyColimits

end CategoryTheory.Limits
