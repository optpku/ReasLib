/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Stacks in groupoids

A stack in groupoids over the site `(C, J)` is a category fibered in groupoids whose projection
is a stack over `(C, J)`. This packages the fiberwise groupoid condition (every fiber is a
groupoid, equivalently every morphism is Cartesian) together with the descent condition.

## Main declarations

* `CategoryTheory.IsStack.InGroupoids` — the stack-in-groupoids condition.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

variable {C : Type u₁} {S : Type u₂} [Category.{v₁} C] [Category.{v₂} S]

end CategoryTheory
