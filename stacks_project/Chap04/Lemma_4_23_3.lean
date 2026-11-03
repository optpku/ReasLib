/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Exactness
import StacksCheckRecall

@[expose] public section

universe vC uC vD uD

namespace CategoryTheory

open Limits

variable {C : Type uC} [Category.{vC} C] [HasFiniteColimits C]
variable {D : Type uD} [Category.{vD} D]
variable (F : C ⥤ D)

/- Lemma 4.23.3 (1): finite coproducts and coequalizers characterize right exactness. -/

/- Lemma 4.23.3 (2): initial objects and pushouts characterize right exactness. -/

end CategoryTheory
