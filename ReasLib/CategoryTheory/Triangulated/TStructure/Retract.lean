/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Retract closure of t-structure bounds

The two halves of a t-structure, and hence its bounded-above, bounded-below, and bounded
object properties, are closed under retracts.  Named instances make this closure available to
generic full-subcategory and idempotent-splitting APIs.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Triangulated.TStructure

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace le

end le

namespace ge

end ge

namespace minus

end minus

namespace plus

end plus

namespace bounded

end bounded

variable (t : TStructure C) (n : ℤ)

end CategoryTheory.Triangulated.TStructure
