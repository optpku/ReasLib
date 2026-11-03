/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Cohomology
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules.GradedSections
open scoped AlgebraicGeometry

universe u

/- Lemma 30.17.3: for a quasi-compact and quasi-separated scheme, localizing the graded
cohomology of all integral twists at a degree-one section gives the cohomology on its
nonvanishing open; the comparison sends `ξ / s^n` to the restriction of `ξ` contracted by
`s^{-n}`. -/

