/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Finite
import StacksCheckRecall

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.9.8: let `f : X ⟶ S` be a finite morphism with `S` quasi-compact and
quasi-separated. Then `X` is a directed limit of schemes finite and of finite presentation over
`S`, with closed-immersion transition maps. -/

