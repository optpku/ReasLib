/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Stage representatives for concrete colimits

When a `Type`-valued functor preserves a colimit, every underlying element of the colimit object
comes from an element at one of the diagram stages.  This is the concrete bridge behind many
filtered-colimit arguments in algebraic categories.
-/

@[expose] public section

open CategoryTheory

universe w vC uC vJ uJ

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C]

end CategoryTheory.Limits
