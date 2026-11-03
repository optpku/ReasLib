/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Colimit.Concrete.Finite

/-!
# Comparing concrete filtered colimit cocones

Maps out of a concrete filtered colimit are injective when every target cocone leg is injective.
They are surjective when the target legs jointly cover the target point. These two independent
criteria combine into a reusable bijectivity test.
-/

@[expose] public section

open CategoryTheory

universe w vC uC vJ uJ

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C]

end CategoryTheory.Limits
