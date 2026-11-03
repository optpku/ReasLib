/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.AssociatedCycle.Variety

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 43.7.1: for a flat morphism of varieties, flat pullback sends the degree-`k`
associated cycle of a coherent module with support dimension at most `k` to the degree shifted
by the canonical relative-dimension gap associated cycle of its pullback. -/

