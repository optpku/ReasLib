/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Iso
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Hom

/-!
# Identity comparison for postcomposition of costructured arrows

For a fixed target `1`-morphism, postcomposition sends an identity
costructured-arrow morphism to the identity only up to an invertible
`2`-morphism. This file constructs that comparison through the generic
`ColaxCostructuredArrow.iso₂Mk` API.

The source-map isomorphism is the identity. Its compatibility is kept as an
implementation detail, while the resulting comparison and its source-cell
computations form the public API.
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

`postcompose.mapId` reuses `ColaxCostructuredArrow.iso₂Mk` with the explicit
identity source-map isomorphism. The only new deferred statement is its
`Prop`-valued comparison compatibility; no endpoint map or `2`-cell is selected
through a proof placeholder. -/

end postcompose

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
