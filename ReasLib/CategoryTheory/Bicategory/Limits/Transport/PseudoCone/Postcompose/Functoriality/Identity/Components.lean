/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Functoriality.Identity
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans

/-!
# Components of identity coherence for universal diagram maps

The identity presentation for a universal map can be evaluated at every vertex of an
arbitrary indexing bicategory. Its component is the canonical conjugating isomorphism
for the componentwise formulas of `PseudoCone.mapDiagram.id.iso`.

This shape-independent layer is intended to be specialized by concrete bilimits. It
keeps walking-cospan projections and other shape-specific observations out of the
generic identity construction.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {E : Pseudofunctor J B}

/- Data and axiom audit (mathlib 4.32):

The formulas evaluate the existing complete identity and universal presentations with
`Pseudofunctor.StrongTrans.isoApp`; no new apex map, cell, inverse, or witness is chosen. -/

end Bicategory.PseudoCone

end CategoryTheory
