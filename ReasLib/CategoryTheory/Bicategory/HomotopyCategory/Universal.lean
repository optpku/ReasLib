/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Object-level factorization through the homotopy category

At the level of objects, functors from the homotopy category are equivalent to pseudofunctors
from the original bicategory into a locally discrete bicategory. This file does not claim a
StrongTrans/Modification-level equivalence.
-/

@[expose] public section

universe w v u vD uD

namespace CategoryTheory.Bicategory.HomotopyCategory

open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
variable {D : Type uD} [Category.{vD} D]

namespace lift

end lift

namespace functorEquiv

end functorEquiv

end CategoryTheory.Bicategory.HomotopyCategory
