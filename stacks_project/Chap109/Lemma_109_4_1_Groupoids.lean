/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap99.Lemma_99_14_8_Groupoids
public import ReasLib.AlgebraicGeometry.PolarizedCurves.Groupoids

/-!
# PolarizedCurves as a category fibred in groupoids over Spec ℤ

The forgetful functor of PolarizedCurves, composed with the identification of
`Sch_fppf` with `Sch / Spec ℤ`, is packaged as an object of `GroupoidsOver specZ`,
together with the inclusion 1-morphism into Polarized.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.PolarizedCurves

end AlgebraicGeometry.PolarizedCurves
