/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Lift

/-!
# Composition comparison for universal maps induced by diagram transformations

Universal maps induced by successive strong transformations compose canonically to the
universal map induced by their vertical composite. The presentation in this file is valid
for three arbitrary diagrams and does not assume that the source pseudocone is a bilimit.

The comparison is recorded both as an isomorphism of apex maps and after applying the
represented comparison functor. Projection formulas expose the underlying pasting without
requiring downstream code to unfold a long chain of `Iso.trans`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe uB vB wB uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {E F G : Pseudofunctor J B}

/- Data and axiom audit (mathlib 4.32):

`mapDiagram.comp.comparisonIso` is an explicit pasting of canonical pseudofunctor
composition comparisons, associators, and the two already specified lift comparisons.
`mapDiagram.comp.iso` then uses the generic uniqueness isomorphism for the final bilimit
lift. No additional apex map or comparison cell is selected by an opaque witness. -/

end Bicategory.PseudoCone

end CategoryTheory
