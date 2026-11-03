/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange

/-!
# Categories fibred in groupoids representable by algebraic spaces

Representability identifies a groupoid fibration with an algebraic space.
Relative representability includes the projection triangle of every slice base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

open AlgebraicSpace

end AlgebraicGeometry

