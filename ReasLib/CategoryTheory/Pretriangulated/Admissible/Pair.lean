/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.Admissible.Orthogonal
public import ReasLib.CategoryTheory.Pretriangulated.Subcategory.Orthogonal
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Admissible Semiorthogonal Pairs

This leaf records the symmetric interface between one-sided admissibility and
a semiorthogonal decomposition by a pair of object properties.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.ObjectProperty.ExtensionProductNotation

universe v u

namespace CategoryTheory.ObjectProperty.Admissible.Pair

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

end CategoryTheory.ObjectProperty.Admissible.Pair
