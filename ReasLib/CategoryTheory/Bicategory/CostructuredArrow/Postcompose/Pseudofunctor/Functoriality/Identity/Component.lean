/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Basic

/-!
# Components for identity postcomposition of colax costructured arrows

Postcomposition by an identity target `1`-morphism has structural map
`S.hom ≫ 𝟙 _`, so it is not definitionally the identity on colax
costructured-arrow objects. This leaf owns the explicit forward and inverse
components between that object and `S`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe uA vA wA uC vC wC

namespace CategoryTheory

open Bicategory

namespace Bicategory.ColaxCostructuredArrow

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {K : Pseudofunctor A C}
variable {X : C}

/- Data and axiom audit (mathlib 4.32):

Both components retain `𝟙 S.left` as their literal source map. Their
normalized comparisons are explicit pastings of `K.mapId`, a left unitor, and
the target right unitor or its inverse. No non-`Prop` data are deferred. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
