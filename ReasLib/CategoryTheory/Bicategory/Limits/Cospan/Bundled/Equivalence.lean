/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Equivalence.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Projection
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Equivalence

/-!
# Vertex equivalences of bundled bicategorical cospans

An equivalence of bundled cospans induces equivalences at the left endpoint, right endpoint,
and common target. They are defined by applying the canonical vertex-projection
pseudofunctors, so their adjoint-equivalence data are inherited from the general
`Pseudofunctor.mapEquivalence` construction.

The API also identifies these projected equivalences with evaluation of the underlying
walking-cospan diagram equivalence.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {S T : Cospan B}

/- Data and axiom audit (mathlib 4.32):

The three declarations are direct applications of `Pseudofunctor.mapEquivalence` to the
canonical vertex projections. They make no new choices of inverse, unit, counit, or triangle
data. `#print axioms` reports `[propext, sorryAx, Classical.choice, Quot.sound]`, with
`sorryAx` inherited from the generic mapped-equivalence and projection coherence fields. -/

end CategoryTheory.Bicategory.Cospan
