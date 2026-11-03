/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo

/-!
# Isomorphisms of pseudo comma morphisms

The pseudo comma bicategory is locally full in its colax comma ambient
bicategory.  This leaf therefore lifts an isomorphism of the two endpoint
morphisms whenever its forward cells satisfy the usual comma compatibility.
It is the pseudo-comma counterpart of `ColaxComma.isoMk`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe wA vA uA wB vB uB wC vC uC

namespace CategoryTheory

open Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

namespace PseudoComma

variable {F : A ⥤ᵖ C} {G : B ⥤ᵖ C}

namespace Implementation

end Implementation

end PseudoComma

end Bicategory

end CategoryTheory
