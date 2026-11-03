/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Newton
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton.Rank

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived

/- Remark 42.46.8 (1): the positive Newton classes of a perfect derived module satisfy
the usual integral recurrence in its Chern classes. -/

/- Remark 42.46.8 (2): `P₁(E) = c₁(E)` in the total nonnegative
Chow-cohomology ring. -/

/- Remark 42.46.8 (3): `P₂(E) = c₁(E) ^ 2 - 2 • c₂(E)` in the total
nonnegative Chow-cohomology ring. -/

/- Remark 42.46.8 (4): `P₃(E) = c₁(E) ^ 3 - 3 • (c₁(E) * c₂(E)) + 3 • c₃(E)`
in the total nonnegative Chow-cohomology ring. -/

/- Remark 42.46.8 (5): `P₄(E)` is the usual fourth Newton polynomial in the Chern
classes, in the total nonnegative Chow-cohomology ring. -/

/- Remark 42.46.8 (6): the degree-`p` Chern character is the rationalized Newton
class divided by `p!`. -/

/- Remark 42.46.8 (7): in degree zero the Chern character is the rationalized
Newton class, which records the virtual rank. -/

end AlgebraicGeometry.ChernClass.Derived

namespace AlgebraicGeometry.ChernPolynomial.Newton

/- Remark 42.46.8 (8): the augmented degree-zero Newton polynomial is not obtained
from a polynomial in the positive Chern variables, so these variables do not recover rank. -/

end AlgebraicGeometry.ChernPolynomial.Newton
