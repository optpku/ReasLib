/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Curve.SemistableReduction.Existence
import ReasLib.AlgebraicGeometry.Curve.SemistableReduction.Bound

open AlgebraicGeometry

universe u

/-
Remark 55.18.2 (Improving the bound)

Results in the literature suggest improving the bound in Theorem 55.18.1. In [DM],
semistable reduction of a curve and its Jacobian are equivalent when the residue field
is perfect; the extension of this comparison to general residue fields is tentative.
For an abelian variety, trivial Galois action on the ℓ-torsion implies semistable
reduction for a prime ℓ ≥ 3 distinct from the residue characteristic. This suggests
choosing ℓ = 5 in formula (55.18.0.1) for B_g, but the source postpones a precise
statement and proof. The checks below record the established bound and its formula,
not the suggested improvement.
-/

