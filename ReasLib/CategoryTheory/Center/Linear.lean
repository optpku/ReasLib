/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Scalar units in the center of a linear category

This leaf constructs the central action of a scalar in a linear category and lifts scalar units to
units of the categorical center.  The construction only needs a semiring, so it is independent of
additive inverses and of complexes.

@stack 0194
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Linear

variable (R : Type w) [Semiring R]
variable (C : Type u) [Category.{v} C] [Preadditive C]

end CategoryTheory.Linear
