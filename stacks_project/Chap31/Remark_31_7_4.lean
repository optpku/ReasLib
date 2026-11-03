/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative.BaseChange.Algebraic

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Remark 31.7.4 (1): with notation and assumptions as in Lemma 31.7.3, the inverse image of
the relative assassin on `X` contains the relative assassin after base change. -/

/- Remark 31.7.4 (2): if `g : S' ⟶ S` is locally quasi-finite, then the inverse image of
the relative assassin equals the relative assassin after base change. -/

/- Remark 31.7.4 (3): the same equality holds whenever every residue-field extension
`κ(g(s')) → κ(s')` induced by `g : S' ⟶ S` is algebraic. -/

