/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Approximation.NoEmbeddedPoints
import StacksCheckRecall

open AlgebraicGeometry
open Set TopologicalSpace

universe u

/- Lemma 31.15.9: A closed subscheme of a Noetherian scheme with no embedded points and
codimension-one irreducible components is an effective Cartier divisor if the ambient stalks
along its support are unique factorization monoids or the ambient scheme is regular. -/

