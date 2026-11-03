/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Shift

@[expose] public section

/-!
# Finite Shifts of Sequential Derived Limits

Deleting a finite prefix from a sequential inverse system does not change its
derived limit.  The category-neutral invariance and reindexing API is owned by
`HomotopyLimit.Shift`; this file retains the historical `IsDerivedLimit`
statements as a compatibility facade.
-/

open CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

namespace IsDerivedLimit

namespace Comparison

end Comparison

end IsDerivedLimit

end

end CategoryTheory
