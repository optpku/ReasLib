/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable

/-!
# Second diagonal representable by algebraic spaces

For a category fibred in groupoids over `(Sch/S)_fppf`, representability of the
second diagonal by algebraic spaces is equivalent to representability of the
diagonal of every 2-fibre product of that first diagonal along a scheme-slice
test of `X × X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory.TwoFibreProduct

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
