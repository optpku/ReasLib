/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linear structure on opposite categories

The opposite of an `R`-linear category is canonically `R`-linear.  Only this forward construction
is an instance; registering a converse construction would create a typeclass-search cycle.
-/

@[expose] public section

noncomputable section

universe w v u

open Opposite

namespace CategoryTheory

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

end CategoryTheory

end
