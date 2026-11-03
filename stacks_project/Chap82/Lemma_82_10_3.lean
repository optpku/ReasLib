/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.AssociatedCycle.Etale
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 82.10.3: In Situation 82.2.1, let `f : X ⟶ Y` be an étale
morphism of good algebraic spaces over `B`. For an integral closed subspace `Z`
of `Y`, the flat pullback `f^*[Z]` is the locally finite unweighted sum of all
irreducible components of the scheme-theoretic inverse image of `Z`. By the
definition of flat pullback on an integral generator, this is the associated
cycle of `Z.inverseImageSubspace f` in the relative dimension of `Z`, expressed
below by its coefficient at every point of `X`. -/

