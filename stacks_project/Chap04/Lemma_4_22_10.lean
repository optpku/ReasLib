/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Representability
import StacksCheckRecall

@[expose] public section

open CategoryTheory.Limits CategoryTheory.Functor Opposite
open scoped CategoryTheory

universe uI vI uC vC

namespace CategoryTheory

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]
variable [IsCofiltered I] (M : I ⥤ C)

/- Lemma 4.22.10: the four standard representability formulations of essential constancy for a
cofiltered diagram are equivalent. -/

end CategoryTheory
