/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.MorphismProperty
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]

/- Lemma 40.9.2: If the slicing source map has a morphism property stable under base
change, then both structure maps of the restricted groupoid scheme have that property. -/

end AlgebraicGeometry.GroupoidScheme
