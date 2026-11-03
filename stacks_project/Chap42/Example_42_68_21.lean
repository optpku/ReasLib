/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ComplementaryDiagonal
import StacksCheckRecall

universe u

/- Example 42.68.21: for a field `k` and unit families `u : Fin a → kˣ` and
`v : Fin b → kˣ`, the determinant of the exact two-periodic complex with
complementary diagonal differentials is the residue-field image of
`(∏ i, u i) / (∏ j, v j)`. -/

