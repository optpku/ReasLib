/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Localization
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

/- 66.27.0.3: an étale morphism `f : ofOver U ⟶ Y` from a scheme identifies its
small étale site with the localization of the small étale site of `Y` at
`SmallEtale.localizationObject f`. The canonical localization functor is an equivalence,
and the source topology equals the topology induced from the slice topology. -/

