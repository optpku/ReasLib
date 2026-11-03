/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
public import ReasLib.AlgebraicTopology.SimplicialSet.Dimension
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018O

# Dimension bounds for simplicial skeletons

The left Kan extension of a truncated simplicial set has no nondegenerate simplices above the
truncation degree. The class-valued dimension bound is the canonical reusable statement; the
pointwise degeneracy theorem is its source-facing elimination rule.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

namespace SSet.Truncated

end SSet.Truncated

namespace SSet

end SSet
