/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ProjectiveSpace.FermatCurve

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpace.FermatCurve
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.FermatCurve

/- Exercise 111.63.5 (1): Let `k` be an algebraically closed field of characteristic `0`. Let
`X : T_0 ^ d + T_1 ^ d - T_2 ^ d = 0 ⊂ P^2_k` be the Fermat curve of degree `d ≥ 3`. Let
`p = [1 : 0 : 1]` and `q = [0 : 1 : 1]` on `X`, and set `D = [p] - [q]`. Then `D` is nontrivial
in the Weil divisor class group. -/

/- Exercise 111.63.5 (2): Let `k` be an algebraically closed field of characteristic `0`. Let
`X : T_0 ^ d + T_1 ^ d - T_2 ^ d = 0 ⊂ P^2_k` be the Fermat curve of degree `d ≥ 3`. Let
`p = [1 : 0 : 1]` and `q = [0 : 1 : 1]` on `X`, and set `D = [p] - [q]`. Then `d D` is trivial
in the Weil divisor class group. -/

/- The multiple `d D` is a principal Weil divisor on the Fermat curve. -/

end AlgebraicGeometry.ProjectiveSpace.FermatCurve
