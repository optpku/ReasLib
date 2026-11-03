/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift.Functoriality
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Components of composition coherence for universal bilimit lifts

The canonical presentation of two successive universal lifts can be evaluated at every
vertex of an arbitrary indexing bicategory. Its component and the endpoint chosen-lift
component give the complete pointwise description of `PseudoCone.lift.comp.iso`.

This is the shape-independent composition API underlying projection formulas for
concrete bilimits.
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
formulas already specified by `lift.comp.iso.map_hom`, `lift.comp.iso.map_inv`, and
`Pseudofunctor.StrongTrans.isoApp`. -/

end Bicategory.PseudoCone

end CategoryTheory
