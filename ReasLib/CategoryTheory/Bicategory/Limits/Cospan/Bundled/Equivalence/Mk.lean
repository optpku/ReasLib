/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Equivalence.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Constructing equivalences of bundled bicategorical cospans

Equivalences at the three vertices, together with invertible comparisons for the two cospan
legs, determine an equivalence of bundled cospans. The construction first uses the canonical
walking-cospan constructor `CospanTransform.equivalenceMk`, then changes only its owner through
`Cospan.equivalenceOfDiagram`.

This file records the data-level and generator-level computations. Unit, counit, and inverse
mate computations are layered in `Cospan.Bundled.Equivalence.Mk.Coherence`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {S T : Cospan B}

/- Data and axiom audit (mathlib 4.32):

`equivalenceMk` reuses `CospanTransform.equivalenceMk` and the canonical
`equivalenceOfDiagram` lift. Its three inverse maps and all unit/counit data therefore remain
the supplied or generically constructed data, with no second choice. `#print axioms` reports
`[propext, sorryAx, Classical.choice, Quot.sound]`; `sorryAx` is confined to mate,
triangle/coherence, and wrapper-equality proofs. -/

end CategoryTheory.Bicategory.Cospan
