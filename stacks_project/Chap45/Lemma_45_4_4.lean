/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowMotive.ProjectiveLine

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents AlgebraicGeometry
open scoped CategoryTheory.MonoidalCategory

universe u

/- Lemma 45.4.4
With notation as in Example 45.3.7 the motive `(X, c₀, 0)` is isomorphic to the
motive `𝟙 = (Spec k, 1, 0)`. The motive `(X, c₂, 0)` is isomorphic to the motive
`𝟙(-1) = (Spec k, 1, -1)`. -/

