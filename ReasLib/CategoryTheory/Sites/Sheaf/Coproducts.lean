/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Preserves
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Sheaves and coproducts on a site

This module re-exports Mathlib's theory of category-valued sheaves and the limits of groups
and commutative groups, including their additive versions. It also re-exports criteria for
a presheaf of types to take an initial object to a terminal object and disjoint coproducts
to products. These criteria use the sheaf condition for the empty presieve and for the
presieve of coproduct inclusions, respectively.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

variable {C : Type u} [Category.{u} C] [HasInitial C]
variable {J : GrothendieckTopology C}
variable {F : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
variable {I : C}
variable {α : Type u} {X : α → C}

namespace CategoryTheory.Presieve

end CategoryTheory.Presieve
