/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.DegenerateComplex.Map
public import ReasLib.AlgebraicTopology.DoldKan.QInftyImage
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The degenerate factor of `QInfty`

This leaf owns the chain-level projection from the alternating-face complex to the degreewise
degenerate complex and its split retraction API.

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

namespace ι

end ι

namespace π

end π

end degenerateComplex

end AlgebraicTopology.DoldKan
