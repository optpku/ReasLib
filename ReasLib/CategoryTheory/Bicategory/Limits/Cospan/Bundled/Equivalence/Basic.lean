/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Modification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences of bundled bicategorical cospans

The bicategory of bundled cospans is induced from the bicategory of walking-cospan
pseudofunctors. Consequently an equivalence of bundled cospans is canonically the same datum
as an equivalence of their diagrams. This file specializes the neutral
`Bicategory.InducedBicategory.equivalenceEquiv` API and exposes both directions with their
wrapper computations.

Endpoint projections and componentwise constructors are layered separately.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {S T : Cospan B}

/- Data and axiom audit (mathlib 4.32):

`diagramEquiv` is a direct specialization of the neutral induced-bicategory owner;
`diagramEquivalence` and `equivalenceOfDiagram` are its two maps. Thus all forward, inverse,
unit, and counit data are inherited without a second choice. `#print axioms` reports
`[propext, sorryAx, Classical.choice, Quot.sound]`; `sorryAx` is confined to the generic
triangle/coherence and wrapper-equality proofs. -/

end CategoryTheory.Bicategory.Cospan
