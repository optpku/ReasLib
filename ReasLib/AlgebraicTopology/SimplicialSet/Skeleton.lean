/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import ReasLib.AlgebraicTopology.SimplicialSet.Dimension

/-!
@stack 017T

# Degreewise API for simplicial-set skeletons

This file exposes the degreewise membership formula, dimension bound, and high-degree
degeneracy rule for the canonical Mathlib subcomplex `SSet.skeleton`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace SSet

namespace skeleton

namespace succ

end succ

end skeleton

end SSet
