/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.NormalCurve.Nagata
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 32.17.1: let `S` be a Nagata scheme and let `f : X ⟶ Y` be a quasi-compact morphism
of schemes locally of finite type over `S`. Then the following are equivalent: `f` is universally
closed; for every `n`, the base change
`𝔸ⁿ_Y ×_Y X ⟶ 𝔸ⁿ_Y` is a closed map; and the one-dimensional normal-curve
valuative lifting condition over `S` holds. -/

