/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Sheaf.Coproducts
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

variable {C : Type u} [Category.{u} C] [HasInitial C]
variable {J : GrothendieckTopology C}
variable {F : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
/- 59.22.1.1: sections of a sheaf over a disjoint coproduct are the product of
the sections over the coproduct summands. -/

