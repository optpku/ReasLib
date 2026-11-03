/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyNoetherianTarget.Counterexample
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory

/- The relevant morphism property records exactly that its target is locally Noetherian. -/
#check
  (AlgebraicGeometry.LocallyNoetherianTarget :
    CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{u})

/- Source-side invariance is expressed by arbitrary precomposition. This avoids the stronger
family-based locality assertion, whose reverse implication fails for the empty étale cover of
an empty source. -/

/- Having locally Noetherian target is local at the target for the étale precoverage. -/

/- An étale open immersion from a locally Noetherian scheme to a non-locally-Noetherian
scheme gives an identity with the property whose composite does not have the property. -/

/- Example 35.32.1: the property of having locally Noetherian target is not preserved by
étale postcomposition. -/

