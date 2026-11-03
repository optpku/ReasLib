/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Cleavage
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of fibered categories along a functor

For a functor `u : C ⥤ D` and a fibered category `X` over `D`, the pullback `u ᵖ X` is the
fibered category over `C` whose total category is the categorical pullback of `X.p` along `u`.
This leaf owns only the object construction and its projection computation.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace FiberedCategoryOver

end FiberedCategoryOver

end CategoryTheory
