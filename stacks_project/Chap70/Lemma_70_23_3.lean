/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FiniteTypeApproximation.SchemeTheoreticImage
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.23.3: In Situation 70.23.1, if `X ⟶ B` is quasi-separated and of
finite type, and a good diagram `X ⟶ W` over `B ⟶ B_i` is given as in 70.23.2.1,
then for `i' ≥ i` the scheme-theoretic image `X_{i'}` of
`X ⟶ B_{i'} ×_{B_i} W` satisfies `X = lim_{i' ≥ i} X_{i'}`. -/

