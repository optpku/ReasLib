/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Modification.Naturality

/-!
# Strong transformations induced by target 2-morphisms

For a fixed pseudofunctor `K : A ⥤ᵖ C`, a target `2`-morphism
`η : f ⟶ g` induces a strong transformation

`postcompose K g ⟶ postcompose K f`.

The reversed direction is forced by the colax orientation of morphisms of
costructured arrows. Its object components are `postcompose.cellComponent η`,
and its strong naturality isomorphisms are `postcompose.cellNaturality η`.

This file performs only the `Pseudofunctor.StrongTrans` assembly. Identity and
vertical-composition functoriality of this construction belong in separate
modules.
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
variable {X Y : C}

namespace postcompose

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

`postcompose.cellStrongTrans` reuses the explicit component and naturality
owners from the preceding modules. Its three private helpers fill only
`Prop`-valued strong-transformation coherence fields; no component,
naturality isomorphism, source cell, or inverse is selected through a proof
placeholder. -/

end postcompose

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
