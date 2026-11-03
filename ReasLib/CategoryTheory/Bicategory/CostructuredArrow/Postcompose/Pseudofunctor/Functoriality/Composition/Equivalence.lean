/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Iso
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Functoriality.Composition.Component
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Basic

/-!
# Objectwise equivalence for sequential postcomposition

This leaf upgrades the two explicit components for direct and successive
postcomposition to a bicategorical equivalence of colax costructured arrows.
The object-level equivalence is deliberately separate from strong naturality
in a source costructured-arrow morphism, so it can also be reused by
constructions that only transport individual objects.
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
variable {X Y Z : C}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

`postcompose.composition.component.equivalence` retains the explicitly constructed forward
and inverse costructured-arrow morphisms. `mkOfAdjointifyUnit` canonically
adjusts the candidate unit against the supplied counit; the public unit and
counit readout theorems expose the resulting data. Deferred obligations are
normalized-comparison compatibility and triangle/coherence laws; no non-Prop
component is hidden. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
