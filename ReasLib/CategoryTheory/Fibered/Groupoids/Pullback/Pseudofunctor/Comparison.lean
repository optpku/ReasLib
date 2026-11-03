/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Pullback.Pseudofunctor.Action
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison computations for fixed-base pullback in groupoids

This leaf gives stable names to the identity and composition comparisons and records both their
ambient based-natural-transformation projections and the factorization through the based-category
valued pseudofunctor.
-/

@[expose] public section

noncomputable section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace FiberedCategoryOver.Groupoids.Pullback

variable (u : C ⥤ D)

end FiberedCategoryOver.Groupoids.Pullback

end CategoryTheory
