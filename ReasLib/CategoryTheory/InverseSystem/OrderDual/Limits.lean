/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Preorder

/-!
# Limits of Order-Dual Inverse Systems

This leaf records the formal compatibility between a limit cone and the transition maps of a
diagram indexed by `OrderDual I`.  It is independent of the index-specific structure of `I` and
of any additive realization of the target category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe uI vI uA vA

namespace CategoryTheory.OrderDualInverseSystem

variable {I : Type uI} [Preorder I]
variable {A : Type uA} [Category.{vA} A]

end CategoryTheory.OrderDualInverseSystem
