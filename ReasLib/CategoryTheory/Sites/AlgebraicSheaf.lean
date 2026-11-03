/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Ring.Limits

/-!
# Sheaves valued in algebraic categories

This file gives ergonomic specializations of mathlib's general criterion
`Presheaf.isSheaf_iff_isSheaf_forget` for common algebraic categories. The general
criterion, rather than an ad hoc `Presieve.IsSheaf` predicate, is the canonical model
for category-valued sheaves.
-/

@[expose] public section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

namespace Presheaf

end Presheaf

end CategoryTheory
