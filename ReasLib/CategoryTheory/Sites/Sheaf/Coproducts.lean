/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Preserves
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Limits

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
