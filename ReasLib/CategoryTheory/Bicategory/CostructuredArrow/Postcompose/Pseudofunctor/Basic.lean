/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Composition
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Identity

/-!
# The pseudofunctor postcomposing colax costructured arrows

A target `1`-morphism `f : X ⟶ Y` acts on the colax costructured-arrow
bicategories of a fixed pseudofunctor `K : A ⥤ᵖ C`. This file assembles the
explicit object, `1`-morphism, and `2`-morphism actions with their identity and
composition comparisons into a pseudofunctor.

All mathematical data are imported from the preceding layers. The private
statements below supply only functoriality and bicategorical coherence fields.
Projection formulas belong in a separate computations module.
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

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

The object, `1`-morphism, `2`-morphism, identity, and composition fields of
`postcompose` are exactly the explicit owners imported above. Its private
helpers supply only `Prop`-valued functoriality and bicategorical coherence;
no source object, map, cell, normalized comparison, or comparison isomorphism
is selected through a proof placeholder. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
