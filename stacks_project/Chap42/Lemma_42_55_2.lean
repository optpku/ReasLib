/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Compactification

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

universe u

/- Lemma 42.55.2 (1): the derived Chern components of the pushed-forward structure module
along the zero section vanish in all positive degrees strictly below the vector-bundle rank. -/

/- Lemma 42.55.2 (2): the degree-r derived Chern operation followed by projective
pushforward and vector-bundle pullback is the signed factorial multiple of the canonical
inclusion pullback as a degree-zero operational class on the projection cospan. -/

