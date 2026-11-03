/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Unibranch
import StacksCheckRecall

/-!
# Unique minimal primes of henselian local rings of decent algebraic spaces

The equivalence and its henselian-local-ring characterizations are owned by
`ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Unibranch`.
-/

universe u

open AlgebraicGeometry AlgebraicSpace TopologicalSpace EtaleNeighborhood

/- Lemma 68.24.1: For a point of a decent algebraic space, unique minimal
primes of all elementary-neighbourhood stalks, unique irreducible components
through their selected points, unibranchness of those stalks, and a unique
minimal prime of the henselian local ring are equivalent. -/

