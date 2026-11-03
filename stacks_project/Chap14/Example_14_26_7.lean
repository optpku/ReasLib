/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.StdSimplex.Contractible
import StacksCheckRecall

/-!
@stack 08Q3

# Source-facing bridge for Example 14.26.7

The explicit last-vertex contraction and the resulting homotopy equivalence are owned by
`SSet.stdSimplex` in ReasLib.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace SSet.stdSimplex

variable (m : ℕ)

/- Example 14.26.7: `Δ[m]` is simplicially homotopy equivalent to the point `Δ[0]`. -/

end SSet.stdSimplex
