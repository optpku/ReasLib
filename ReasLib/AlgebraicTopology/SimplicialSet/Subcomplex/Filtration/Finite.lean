/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.Subcomplex.Filtration
public import Mathlib.SetTheory.Cardinal.Finite

/-!
@stack 018S

# Finite filtrations by missing simplices

This file isolates the finiteness and cardinality layer used to construct a finite
single-simplex filtration. The underlying attachment-valued filtration API does not depend on
these imports.
-/

@[expose] public section

open CategoryTheory

universe u

namespace SSet.Subcomplex

variable {V : SSet.{u}}

namespace N

end N

namespace singleSimplex

end singleSimplex

end SSet.Subcomplex
