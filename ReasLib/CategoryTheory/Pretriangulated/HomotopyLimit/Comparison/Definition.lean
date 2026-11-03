/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparisons with Sequential Homotopy Limits

A `HomotopyLimit.Comparison` compares a cone over a sequential inverse system
with an explicit homotopy-limit presentation.  Naturality belongs to the source
cone, so downstream constructions do not need to carry a separate compatible
family of stage maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u v

namespace CategoryTheory.HomotopyLimit

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Comparison

end Comparison

end CategoryTheory.HomotopyLimit
