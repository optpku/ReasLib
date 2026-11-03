/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Cohomology.IdealTensor

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 53.22.2 (1): under the Situation 53.6.2 hypotheses, if the degree of an
invertible module exceeds `2 * genus X - 2 + deg Z`, then the first cohomology of
`Z.toModule ⊗ L` vanishes. -/

/- Lemma 53.22.2 (2): under the same hypotheses and strict degree bound, either
`H⁰(X, Z.toModule ⊗ L)` is nonzero, or `genus X = 0` and the degree of `L` is
`deg Z - 1`. -/

/- Lemma 53.22.2 (3): in the exceptional case with empty `Z`, the curve is
isomorphic over `k` to the projective line and `L` is isomorphic to the pullback
of the degree `-1` twisting sheaf. -/

end AlgebraicGeometry.SchemeOverField
