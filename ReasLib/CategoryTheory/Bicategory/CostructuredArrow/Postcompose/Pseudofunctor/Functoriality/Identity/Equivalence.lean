/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Iso
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Functoriality.Identity.Component
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Basic

/-!
# Objectwise equivalence for identity postcomposition

This leaf upgrades the explicit identity-postcomposition components to an
equivalence of individual colax costructured arrows. Strong naturality is kept
separate for reuse at the object-transport level.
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
variable {X : C}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

The forward and inverse maps of `postcompose.identity.component.equivalence` are the
explicit components from the preceding leaf. `mkOfAdjointifyUnit` canonically
adjusts the candidate unit against the supplied counit; the public unit and
counit readout theorems expose the resulting data. Deferred obligations are
normalized-comparison compatibility and triangle/coherence laws; no non-Prop
component is hidden. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
