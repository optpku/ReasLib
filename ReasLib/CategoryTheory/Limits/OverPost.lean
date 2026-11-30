/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.GuitartExact.Over
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

/-!
# Right adjoints in slice-product squares

This file owns the comparison between the right adjoints in the slice square
obtained by postcomposing along a functor that preserves binary products.
The existing `TwoSquare.overPost` namespace supplies the mathematical context,
so the public declarations do not repeat a slice- or product-specific prefix.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u1 u2 v1 v2

noncomputable section

namespace CategoryTheory.TwoSquare.overPost

variable {C : Type u1} [Category.{v1} C]
variable {D : Type u2} [Category.{v2} D]
variable (u : D ⥤ C)
variable [HasBinaryProducts C] [HasBinaryProducts D]

end CategoryTheory.TwoSquare.overPost
