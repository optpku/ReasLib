/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Kernels of Localization Models

Any localization functor is obtained from the canonical localization model by an equivalence of
target categories.  Consequently, its objectwise kernel is independent of the chosen model.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.MorphismProperty.Localization

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

end CategoryTheory.MorphismProperty.Localization
