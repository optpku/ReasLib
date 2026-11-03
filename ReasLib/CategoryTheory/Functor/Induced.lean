/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Factoring a functor through its induced category

Every functor `F : A ⥤ B` factors canonically through the category induced on
its object map.  The first factor retains the objects of `A` and regards every
mapped morphism as a morphism in `InducedCategory B F.obj`.
-/

@[expose] public section

universe vA vB uA uB

namespace CategoryTheory

namespace Functor

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Functor

end CategoryTheory
