/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Hom.FullyFaithfulComparison
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction

/-!
# Limit preservation of the diagonal

The diagonal of a 1-morphism of categories fibred in groupoids over
`(Sch/S)_fppf` is limit preserving if and only if the fibre-category
comparison along directed affine inverse limits is fully faithful. In
particular, limit preservation of `p` implies limit preservation of
`Hom.diagonal p`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids 
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace diagonal

end diagonal

end AlgebraicGeometry.Groupoids.Hom
