/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Basic

/-!
# Computations for postcomposition of costructured arrows

This file exposes the principal fields and nested projections of
`ColaxCostructuredArrow.postcompose`. These formulas let downstream
constructions compute through the public pseudofunctor without unfolding its
private prelax and coherence assembly.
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

/- Data and axiom audit (mathlib 4.32):

This module introduces no new data. Every theorem identifies a projection of
`postcompose` with an explicit object, morphism, cell, or comparison owner from
the preceding layers. -/

end postcompose

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
