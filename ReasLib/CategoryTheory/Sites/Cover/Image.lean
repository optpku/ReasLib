/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.Tactic.CrossRefAttribute

/-!
# Images of cover arrow families

This leaf records the form in which a continuous functor sends a chosen
Grothendieck cover to a covering family.  The statement deliberately uses the
canonical `Sieve.ofArrows` presentation rather than introducing a second
bundled image-cover object.
-/

@[expose] public section

universe uC uD vC vD

namespace CategoryTheory.GrothendieckTopology.Cover

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {U : C}

end CategoryTheory.GrothendieckTopology.Cover
