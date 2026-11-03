/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowCohomology.GradedRing

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Definition 82.26.2: In Situation 82.2.1, for good `X / B`, the Chow
cohomology of `X` is the graded `ℤ`-algebra `ring δ f` whose degree-`p`
component is `degree δ f p`, i.e. `A^p(X ⟶ X)`, the bivariant classes of
`𝟙 X` on Chow groups. No commutativity is asserted. -/

