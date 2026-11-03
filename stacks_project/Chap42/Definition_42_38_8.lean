/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Total
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry

universe u

/- Definition 42.38.8 (1): For `0 ≤ i ≤ r`, the `i`th Chern class of a rank-`r`
finite locally free module `E` is the degree-`i` bivariant class `ChernClass.FixedRank.component`. -/

/- Definition 42.38.8 (2): The total Chern class `c(E)` is the sum of its homogeneous
components `c₀(E), …, cᵣ(E)`, viewed in the nonhomogeneous Chow-cohomology ring. -/

