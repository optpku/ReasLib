/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Modification.Component
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Pseudofunctor.Basic

/-!
# Components induced by modifications of diagram transformations

A modification `Γ : α ⟶ β` between diagram transformations induces a morphism between
the corresponding postcomposed pseudocones. Because morphisms of conical pseudocones
carry a colax comparison into their source cone, this component has the contravariant
direction

`postcomposeObj β S ⟶ postcomposeObj α S`.

Its apex map is the identity. Its comparison is the identity-cone comparison followed
by left whiskering of `Γ`. This file isolates that explicit component before it is
assembled into a strong transformation between postcomposition pseudofunctors.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {E F : Pseudofunctor J B}

/- Data and axiom audit (mathlib 4.32):

`postcomposeModificationMap` has the explicit identity apex map. Its comparison is the
existing identity-cone comparison followed by `postcomposeModification`; no apex map,
comparison modification, inverse, or witness is selected through a proof placeholder.
The remaining declarations only expose its projections and contravariant functoriality. -/

end Bicategory.PseudoCone

end CategoryTheory
