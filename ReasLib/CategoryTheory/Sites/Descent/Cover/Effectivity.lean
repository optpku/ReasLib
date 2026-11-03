/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Sites.Cover.Image
import Mathlib.Tactic.CrossRefAttribute

/-!
# Effectivity for cover descent

The basic interface separates the fully faithful half of descent, supplied by
a prestack, from the essential-surjectivity half.  A second theorem combines it
with the image of a cover along a continuous functor.
-/

@[expose] public section

universe t u uC uD u' v vC vD v'

namespace CategoryTheory

open Bicategory

namespace Pseudofunctor

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (F : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{v', u'})

end Pseudofunctor

end CategoryTheory
