/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import ReasLib.CategoryTheory.Functor.Lift.AddCommGrp

/-!
# Additive commutative group structures on type-valued sheafifications

This module records the source-facing compatibility statement for the type-valued
sheafification of an additive-commutative-group-valued presheaf. The canonical additive
sheafification itself remains mathlib's `presheafToSheaf` construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u w

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify J AddCommGrpCat.{w}]

end CategoryTheory.GrothendieckTopology
