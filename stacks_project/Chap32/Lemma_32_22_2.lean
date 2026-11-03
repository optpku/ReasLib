/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Existence
import StacksCheckRecall

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.22.2: in Situation 32.22.1, if `X ⟶ S` is quasi-separated and of finite
type, then after some stage `i` there is a diagram `X ⟶ W` over `S ⟶ S_i` with
`W ⟶ S_i` of finite type, and the induced morphism
`X ⟶ S ×_{S_i} W` is a closed immersion. -/

