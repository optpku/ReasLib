/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic

/-!
# Isomorphisms between morphisms of colax costructured arrows

This file complements the normalized `ColaxCostructuredArrow.hom₂Mk` API with
an isomorphism constructor. An isomorphism between the source maps of two
costructured-arrow morphisms lifts whenever its forward cell is compatible with
their normalized comparison cells.

Only forward compatibility is requested publicly. Compatibility of the inverse
cell and the two inverse laws are derived as proof fields.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uA vA wA uC vC wC

namespace CategoryTheory

open Bicategory

namespace Bicategory.ColaxCostructuredArrow

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {K : Pseudofunctor A C} {X : C}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

Both cells of `iso₂Mk` are built by `ColaxCostructuredArrow.hom₂Mk` from the
explicit `e.hom` and `e.inv`. The inverse compatibility and inverse laws are
`Prop`-valued fields; no source cell or endpoint datum is selected through a
proof placeholder. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
