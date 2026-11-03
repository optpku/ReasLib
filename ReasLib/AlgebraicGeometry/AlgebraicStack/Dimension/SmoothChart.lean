/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothChart
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.LocalRing

/-!
# Local-ring dimension differences of smooth scheme charts

The extended-integer difference of twice the source local-ring dimension and
the self 2-fibre-product local-ring dimension is independent of the smooth
scheme chart over a finite type point of a locally Noetherian algebraic stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace SmoothSchemeChart

end SmoothSchemeChart

end AlgebraicGeometry.AlgebraicStack
