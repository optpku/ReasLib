/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.SmoothH0.StructureMorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.StableDeligneMumford
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Smooth.Density

/-!
# Inclusion of smooth proper genus-`g` curves into stable curves

For `2 ≤ g`, the object property of `ℳ_g` is contained in that of `ℳ̄_g`.
The induced 1-morphism of full subcategories of `𝒞urves` is an open
immersion, and the image of `CohStack.Points.map` is the open dense
subset `|ℳ_g| ⊂ |ℳ̄_g|`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

end Curves
end Spaces
end AlgebraicGeometry.AlgebraicSpace
