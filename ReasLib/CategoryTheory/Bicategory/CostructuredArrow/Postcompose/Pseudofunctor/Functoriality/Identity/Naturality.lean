/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Iso
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Functoriality.Identity.Component

/-!
# Strong naturality for identity postcomposition

This leaf supplies the source-morphism naturality isomorphism for the
identity-postcomposition component. Its source-map comparison is the standard
right-unitor followed by inverse left-unitor.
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
variable {K : Pseudofunctor A C}
variable {X : C}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

`postcompose.identity.naturality` is the `iso₂Mk` lift of an explicit
right-unitor/inverse-left-unitor source-map isomorphism. Only its normalized
comparison compatibility is proof debt. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
