/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.WeilCohomology.HodgeRegrading

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

/- Example 45.11.1: over `k = F = ℂ`, Hodge-bigraded cohomology regraded by
`(p, q) ↦ 3 * p - q` yields a ℚ-linear realization `G` of Chow motives in
graded ℂ-vector spaces with `G(𝟙(1))` still in degree `-2`; the resulting
classical Weil data can fail range vanishing, since an elliptic curve has
`Module.finrank ℂ` of `G^{-1}(h(E))` equal to `1`. -/

