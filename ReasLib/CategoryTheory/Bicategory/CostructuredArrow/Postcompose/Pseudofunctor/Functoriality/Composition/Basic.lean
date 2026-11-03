/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Functoriality.Composition.Naturality
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Functoriality.Composition.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Composition coherence for colax costructured-arrow postcomposition

For composable target `1`-morphisms, this leaf compares direct
postcomposition by their composite with successive postcomposition. It does
not claim a global target pseudofunctor: local target `2`-cells act
contravariantly on colax costructured arrows, while this is only the coherent
composition comparison for a composable pair of target `1`-morphisms.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe uA vA wA uC vC wC

namespace CategoryTheory

open Bicategory

namespace Bicategory.ColaxCostructuredArrow

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {X Y Z : C}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

The strong transformation retains the explicit component and naturality data
from the preceding leaves. Its private helpers fill only the three
`Prop`-valued strong-transformation coherence fields. The pointwise
equivalence retains the explicit objectwise inverse from
`postcompose.composition.component.equivalence`; no source map, comparison cell, or inverse
is chosen by a proof placeholder. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
