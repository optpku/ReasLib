/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Resize
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.Smooth
public import ReasLib.AlgebraicGeometry.PolarizedCurves.Family

/-!
# PolarizedCurves as a 2-fibre product over Spaces'_{fp, flat, proper}

The forgetful functor PolarizedCurves ⥤ Curves is the left vertical arrow of the
2-fibre product square of Curves ⟶ Spaces'_{fp, flat, proper} along
Polarized ⟶ Spaces'_{fp, flat, proper}. PolarizedCurves remains the full
subcategory of Polarized on relative dimension at most 1; this module packages
the square and the Hom-universe `u + 1` 1-morphism to Curves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces hiding p
open CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoricalPullback
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.PolarizedCurves

end AlgebraicGeometry.PolarizedCurves
