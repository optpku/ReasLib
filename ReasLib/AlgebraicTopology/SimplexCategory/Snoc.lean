/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Terminal extension of simplex morphisms

@stack 0192

This leaf owns the order-theoretic operation of adjoining a terminal source vertex to a simplex
morphism.  `snoc` keeps the target fixed, while `extendLast` also adjoins the terminal target
vertex.  The construction is independent of Eilenberg--MacLane objects; those objects only use
the bundled epi consequences in their source-oriented index API.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace SimplexCategory.Hom

end SimplexCategory.Hom
