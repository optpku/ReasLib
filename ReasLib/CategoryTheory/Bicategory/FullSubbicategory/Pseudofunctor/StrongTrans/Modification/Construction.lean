/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor.StrongTrans.Lift.Construction
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# Modifications between lifted strong transformations

An ambient modification lifts pointwise between the canonical bilateral lifts of its source and
target strong transformations. Its `2`-morphism components are unchanged after forgetting the
full-subbicategory wrapper.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

universe w v u wA vA uA

namespace ObjectProperty.FullSubbicategory.StrongTrans.Modification

variable {D : Type u} [Bicategory.{w, v} D]
variable {P : ObjectProperty D}
variable {A : Type uA} [Bicategory.{wA, vA} A]
variable (F G : Pseudofunctor A D)
variable (hF : ∀ X : A, P (F.obj X)) (hG : ∀ X : A, P (G.obj X))
variable {η θ : Pseudofunctor.StrongTrans F G}

end ObjectProperty.FullSubbicategory.StrongTrans.Modification

end CategoryTheory
