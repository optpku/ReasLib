/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps between simple intermediate-field extensions

This leaf owns the canonical map from `M⟮x⟯` to `L⟮x⟯` in a tower of fields.
It is independent of any geometric property of the associated spectrum map.
-/

@[expose] public section

open IntermediateField

universe u

namespace IntermediateField.Adjoin.Simple

variable {M L K : Type u}
variable [Field M] [Field L] [Field K]
variable [Algebra M L] [Algebra L K] [Algebra M K] [IsScalarTower M L K]

end IntermediateField.Adjoin.Simple
