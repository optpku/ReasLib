/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Existence from Computing Objects

This leaf turns objectwise computing data along denominators into source-defined derived functors
everywhere. The primary conclusions retain essential constancy; weaker Mathlib pointwise
Kan-extension existence is exposed as a companion API. The construction is independent of any
concrete derived-category model.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']

end CategoryTheory.Functor
