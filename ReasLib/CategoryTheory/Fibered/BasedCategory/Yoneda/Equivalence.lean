/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Yoneda.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# The based Yoneda equivalence

This file owns the choice-free property that identity-slice evaluation is an equivalence for a
category fibred in groupoids. Explicit inverse data obtained from a cleavage live in the focused
`Yoneda.Section` subtree.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace BasedCategory.Yoneda

end BasedCategory.Yoneda

end CategoryTheory
