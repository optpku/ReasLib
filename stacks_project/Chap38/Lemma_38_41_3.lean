/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.CartierFiltration
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ModuleRestriction ZeroObject

universe u

/- Lemma 38.41.3: a perfect scheme module of Tor dimension at most one which
vanishes on `U` acquires paired locally finite Cartier-rank filtrations after a
`U`-admissible blowup. -/

