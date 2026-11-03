/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Strictification

import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

open scoped Bicategory

universe vC vS uC uAux

variable {C : Type uC} [Category.{vC} C]
variable {S : Type (max uC (max vC uAux))} [Category.{max vC vS} S]
variable (p : S ⥤ C) [p.IsFibered]

/- Lemma 4.36.4: every fibred category over `C` is bicategorically equivalent over `C` to a
split fibred category, equivalently to the co-Grothendieck category of a contravariant strict
`Cat`-valued functor. The saturated same-owner theorem is the canonical formal statement. -/

end CategoryTheory
