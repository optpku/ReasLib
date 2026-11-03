/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Tensor

@[expose] public section

open CategoryTheory
open scoped MonoidalCategory

universe u

namespace AlgebraicGeometry.ChernClass.Theory

/- Lemma 42.43.4 (1): For finite locally free modules `E` and `F` of ranks `r` and
`s`, the first Chern class of `E ⊗ F` is `r * c₁(F) + s * c₁(E)`. -/

/- Lemma 42.43.4 (2): For finite locally free modules `E` and `F` of ranks `r` and
`s`, the second Chern class of `E ⊗ F` has the stated rank-weighted expansion in
the first two Chern classes of `E` and `F`. -/

end AlgebraicGeometry.ChernClass.Theory
