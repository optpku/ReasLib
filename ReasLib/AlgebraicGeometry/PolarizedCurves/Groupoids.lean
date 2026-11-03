/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PolarizedCurves.Family
public import ReasLib.AlgebraicGeometry.Polarized.Groupoids
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell

/-!
# Groupoid fibrations of polarized curves

Polarized curve families form a category fibred in groupoids over schemes over
`Spec ℤ`, with a canonical inclusion into polarized proper scheme families.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.PolarizedCurves

end AlgebraicGeometry.PolarizedCurves
