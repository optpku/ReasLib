/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Composition
public import ReasLib.CategoryTheory.Fibered.InSetoids.Basic

/-!
# Composition of setoid fibrations

Closure of the intrinsic projection-level owner under composition.
-/

@[expose] public section

universe uA uB uC vA vB vC

namespace CategoryTheory.Functor.IsFibered.InSetoids.Comp

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]

end CategoryTheory.Functor.IsFibered.InSetoids.Comp
