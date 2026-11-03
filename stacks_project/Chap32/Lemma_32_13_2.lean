/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Proper
import StacksCheckRecall

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.13.2: let `f : X ⟶ S` be a proper morphism with `S` quasi-compact and
quasi-separated. Then `X` is a directed limit of schemes `X_i` proper and of finite presentation
over `S`, such that all transition morphisms and all projections `X ⟶ X_i` are closed
immersions. -/

