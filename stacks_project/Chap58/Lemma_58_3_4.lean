/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Action.Finite.Exact
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped FintypeCatDiscrete

universe u

/- Lemma 58.3.4: Let `G` be a topological group. Let `F` be an exact functor from
finite continuous `G`-sets to sets with finite values. Then `F` is isomorphic to
the functor (58.3.2.1). -/

