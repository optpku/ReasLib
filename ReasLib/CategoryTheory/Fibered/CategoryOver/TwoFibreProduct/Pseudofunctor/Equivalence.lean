/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.TwoFibreProduct.Pseudofunctor.Action
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences induced by fibred-category two-fibre products

This leaf exposes the apex-facing equivalence and its structural components. The generic
`Pseudofunctor.mapEquivalence` construction remains the data owner.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.TwoFibreProduct

end FiberedCategoryOver.TwoFibreProduct

end CategoryTheory
