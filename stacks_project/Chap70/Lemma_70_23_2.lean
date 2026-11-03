/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FiniteTypeApproximation.Existence
import StacksCheckRecall

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.23.2: in Situation 70.23.1, if `X ⟶ B` is quasi-separated and of
finite type, then after some stage `i` there is a diagram `X ⟶ W` over
`B ⟶ B_i` with `W ⟶ B_i` of finite type, and the induced morphism
`X ⟶ B ×_{B_i} W` is a closed immersion. -/

