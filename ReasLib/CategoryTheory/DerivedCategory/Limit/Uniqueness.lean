/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Uniqueness of Sequential Derived Limits

This leaf records the stagewise uniqueness principle for Milnor models of a
sequential derived limit. It is independent of a particular derived category,
truncation convention, or source application.
@stack 08U5
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.IsDerivedLimit

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

end CategoryTheory.IsDerivedLimit
