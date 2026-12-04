/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian

/-!
# Čech constructions for a fixed target

This module re-exports presheaf restriction to a slice and the associated additive Čech
cochain complexes for indexed families of arrows into a fixed object. It also re-exports
Čech nerves built from the iterated fibre products of such a family and their free-abelian
Yoneda chain complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Cech.FixedTarget

variable {C : Type u} [Category.{v} C] {U : C} {I : Type w}
variable (family : I → Over U) [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]
variable (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v})

end CategoryTheory.Cech.FixedTarget

end
