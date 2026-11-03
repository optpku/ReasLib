/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018E

# One-coskeletality of nerves and standard simplices

The one-coskeletal statement for nerves of thin categories is a reusable owner for the
standard-simplex comparison used throughout simplicial arguments.  The public API is expressed in
the existing `SSet.stdSimplex` namespace; the chapter does not need to expose the pointwise cone
construction used by one particular proof.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe v u

namespace CategoryTheory.Nerve

end CategoryTheory.Nerve

namespace SSet.stdSimplex

end SSet.stdSimplex
