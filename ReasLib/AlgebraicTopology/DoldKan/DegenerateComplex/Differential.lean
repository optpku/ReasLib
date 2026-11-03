/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.DegenerateSubobject
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degreewise degenerate complexes

This leaf owns the alternating-face differential restricted to degreewise degenerate subobjects,
the resulting chain complex, and its canonical inclusion.

@stack 019A
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject AlgebraicTopology
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.DoldKan

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [HasZeroObject C] [HasBinaryCoproducts C] [HasImages C]

namespace degenerateComplex

end degenerateComplex

namespace degenerateComplex

end degenerateComplex

end AlgebraicTopology.DoldKan
