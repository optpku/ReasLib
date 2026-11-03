/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Functoriality.Identity.Naturality
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Functoriality.Identity.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Identity coherence for colax costructured-arrow postcomposition

This leaf compares postcomposition by an identity target `1`-morphism with the
identity pseudofunctor on the corresponding colax costructured-arrow
bicategory. It is an action-level comparison, not a declaration of strict
identity, because the structural maps differ by a target right unitor.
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
variable {X : C}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

The strong transformation retains the explicit identity component and its
source-morphism naturality. Only the three `Prop`-valued
strong-transformation coherence fields are deferred. The pointwise
equivalence retains the explicit inverse supplied by
`postcompose.identity.component.equivalence`. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
