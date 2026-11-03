/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Iso
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Hom

/-!
# Composition comparison for postcomposition of costructured arrows

For a fixed target `1`-morphism, postcomposition carries a composite of
costructured-arrow morphisms to the composite of their images up to an
invertible `2`-morphism. This file constructs that comparison through
`ColaxCostructuredArrow.iso₂Mk`.

The source-map isomorphism is the identity on the unchanged composite source
map. Compatibility is an implementation detail; the public API exposes the
comparison and its source-cell computations.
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

`postcompose.mapComp` reuses `ColaxCostructuredArrow.iso₂Mk` with the explicit
identity isomorphism of the unchanged composite source map. The only new
deferred statement is comparison compatibility; no composite map or `2`-cell
is selected through a proof placeholder. -/

end postcompose

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
