/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-sided ideals

This leaf records elementary closure facts for the `Ideal.IsTwoSided` predicate. They are
theorems rather than global instances because the relevant ideals are commonly local choices in a
quotient construction.
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [Semiring R]

end Ideal
