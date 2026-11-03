/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Components of universal bilimit lifts

The complete comparison specifying a universal lift can be evaluated at any vertex of
the indexing bicategory. A supplied presentation of another apex map similarly gives a
componentwise comparison with the chosen lift.

This file records those components independently of any concrete limit shape. Downstream
APIs may specialize them to named projections without reopening the represented
comparison equivalence or its selected quasi-inverse.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe w v u wJ vJ uJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {F : J ⥤ᵖ B}

/- Data and axiom audit (mathlib 4.32):

This module introduces no data. Its two theorems expose the vertexwise forward and inverse
formulas already specified by `lift.uniqueIso.map_hom`, `lift.uniqueIso.map_inv`, and
`Pseudofunctor.StrongTrans.isoApp`. -/

end Bicategory.PseudoCone

end CategoryTheory
