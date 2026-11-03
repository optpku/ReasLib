/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Yoneda
import StacksCheckRecall

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

section

variable (X : C)

/- Example 59.9.2: for an object `X` of `C`, the rule `U ↦ (U ⟶ X)` with
precomposition along morphisms is the representable presheaf
`CategoryTheory.yoneda.obj X : Cᵒᵖ ⥤ Type v`.
Representable presheaves need not be sheaves for every topology. -/

#check (CategoryTheory.yoneda.obj X : Cᵒᵖ ⥤ Type v)

end

end CategoryTheory
