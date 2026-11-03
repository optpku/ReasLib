/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Positive
public import ReasLib.CategoryTheory.InverseSystem.OrderDual.Limits

/-!
# Limits of Positive Inverse Systems

This leaf specializes the generic order-dual limit compatibility to the successor map of a positive
inverse system.  It is independent of any additive or concrete realization of the target category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CategoryTheory.PNatInverseSystem

variable {C : Type u} [Category.{v} C]

end CategoryTheory.PNatInverseSystem
