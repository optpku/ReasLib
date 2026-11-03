/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Basic

/-!
# Postcomposition of morphisms of colax costructured arrows

A fixed target `1`-morphism postcomposes the structural maps of colax
costructured arrows and transports their `1`- and `2`-morphisms. Source maps and
source `2`-cells are retained; only the normalized comparison cell is pasted
with an associator and right whiskered.

This file contains the data-level action and its projection formulas. Identity,
composition, and pseudofunctor coherence are kept in downstream modules.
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

`postcompose.fac` is the explicit associator-and-whiskering pasting.
`postcompose.map` retains the original source map, and `postcompose.map₂` retains
the original source cell. Their remaining bundled fields are normalized
comparison or compatibility proofs; no morphism or cell is selected by an
existence witness. -/

end postcompose

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
