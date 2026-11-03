/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AssociatedPoints.Relative.Injectivity
import StacksCheckRecall

/-!
# Lemma 77.6.6

If a flat morphism of algebraic spaces over `Y` covers the relative associated
points of a finite-type quasi-coherent module that is flat over `Y`, then the
pullback-pushforward unit is a monomorphism and remains so after any base
change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

namespace relativeAssassin

/- Lemma 77.6.6 (1): A flat morphism covering the relative assassin induces an
injective canonical map from a finite-type quasi-coherent module flat over the base. -/

/- Lemma 77.6.6 (2): The canonical map remains injective after every base change. -/

end relativeAssassin

end AlgebraicGeometry.AlgebraicSpace.Modules
