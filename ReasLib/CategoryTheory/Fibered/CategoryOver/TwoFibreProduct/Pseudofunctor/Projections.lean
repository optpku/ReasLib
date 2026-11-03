/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.TwoFibreProduct.Pseudofunctor.Equivalence
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Pseudofunctor.Projections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection transformations for fibred-category two-fibre products

This leaf specializes the generic locally induced projection strong transformations and exposes
their components and both directions of their naturality comparisons.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.TwoFibreProduct

end FiberedCategoryOver.TwoFibreProduct

end CategoryTheory
