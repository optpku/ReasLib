/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import ReasLib.CategoryTheory.Generator.Subobject
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generator characterizations of Grothendieck abelian categories

At any universe where the category is locally small and has filtered colimits, Mathlib's
equivalence-invariant Grothendieck owner is equivalent to size-indexed `AB5` plus a separator.
The source-facing proper-subobject formulation is exposed as a separate companion.
-/

@[expose] public section

open CategoryTheory.Limits

universe w v u

namespace CategoryTheory

namespace IsGrothendieckAbelian

variable (C : Type u) [Category.{v} C] [Abelian C]
  [LocallySmall.{w} C] [HasFilteredColimitsOfSize.{w, w} C]

end IsGrothendieckAbelian
end CategoryTheory
