/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricallyUnibranch

/-!
# Unique minimal primes of étale local rings

For an algebraic space, unique minimal primes of stalks of étale scheme neighbourhoods,
unique irreducible components through the selected points, unibranchness and geometric
unibranchness of those local rings, and unique minimal primes of the étale-site stalks
at geometric points over the given point are equivalent.
-/

universe u

open AlgebraicGeometry AlgebraicSpace TopologicalSpace EtaleNeighborhood

/- Lemma 66.23.1: the five criteria for local geometric unibranchness are equivalent. -/

