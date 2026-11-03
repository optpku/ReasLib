/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
public import ReasLib.CategoryTheory.Fibered.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of fibred-category projections

The projection of a fibred category may be postcomposed with any fibred
functor.  This changes the base without choosing a cleavage or an indexed
presentation.
-/

@[expose] public section

universe uA uB uC vA vB vC

namespace CategoryTheory.FiberedCategoryOver

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]

namespace comp

end comp

end CategoryTheory.FiberedCategoryOver
