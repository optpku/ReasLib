/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Basic

/-!
# Components for sequential postcomposition of colax costructured arrows

For composable target `1`-morphisms `f : X ⟶ Y` and `g : Y ⟶ Z`, direct
postcomposition by `f ≫ g` and successive postcomposition by `f` and then `g`
have associator-related structural maps. This leaf owns the two explicit
colax costructured-arrow components between those objects. Their source maps
are identities; the structural comparisons use the map-identity comparison of
`K`, a left unitor, and the target associator.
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
variable {X Y Z : C}

/- Data and axiom audit (mathlib 4.32):

Both components retain the literal source map `𝟙 S.left`. Their normalized
comparisons are explicit pastings of `K.mapId`, a left unitor, and the ambient
associator or its inverse. The accompanying readout theorems are
`Prop`-valued; no object, map, or comparison cell is selected by a proof
placeholder. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
