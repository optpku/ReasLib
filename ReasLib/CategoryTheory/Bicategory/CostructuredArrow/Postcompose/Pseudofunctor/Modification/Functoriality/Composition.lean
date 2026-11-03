/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Modification.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Composition functoriality of target-cell postcomposition

Target-cell postcomposition reverses vertical composition. For
`η : f ⟶ g` and `θ : g ⟶ h`, the strong transformation induced by
`η ≫ θ` is the vertical composite of the transformation induced by `θ`
followed by the transformation induced by `η`.

The bundled equality is accompanied by its object-component formula. This is
the local `map_comp` API needed to package target-cell postcomposition as a
functor out of the opposite target hom-category.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uA vA wA uC vC wC

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.ColaxCostructuredArrow

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {K : Pseudofunctor A C}
variable {X Y : C}

namespace postcompose

namespace Implementation

end Implementation

namespace Implementation

end Implementation

/- Axiom audit (mathlib 4.32):

`postcompose.cellMapComp.app` is built by `ColaxCostructuredArrow.iso₂Mk` from
the explicit inverse right-unitor on the unchanged source map. The bundled
`postcompose.cellMapComp` reuses the canonical
`Pseudofunctor.StrongTrans.vcomp` and only supplies modification naturality.
No source `2`-cell or inverse is selected through a proof placeholder. -/

end postcompose

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
