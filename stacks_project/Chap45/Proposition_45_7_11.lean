/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.WeilCohomology.MotivicRealization.ClassicalAxioms

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

/- Proposition 45.7.11: a classical Weil cohomology theory over an algebraically
closed field `k` with coefficients in a characteristic-zero field `F` is a ℚ-linear
strong monoidal functor `G` from Chow motives to graded `F`-vector spaces together
with `F[2] ≅ G(𝟙(1))`, such that `G(h(X))` vanishes in negative degrees and
`Module.finrank F` of degree zero equals `1` for every smooth projective variety `X`.
Given a `ClassicalCore`, range vanishing and a bijective top-degree trace are
equivalent to those two extra conditions. -/

