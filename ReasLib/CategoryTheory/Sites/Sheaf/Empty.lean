/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Preserves

/-!
# The empty-presieve sheaf condition

For a type-valued presheaf, being a sheaf for the empty presieve is exactly
the terminality of the corresponding section type.
-/

@[expose] public section

open Opposite CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Presieve

variable {C : Type u} [Category.{v} C] {U : C}

end CategoryTheory.Presieve
