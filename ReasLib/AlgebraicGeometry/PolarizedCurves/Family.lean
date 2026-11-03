/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Polarized.ToSpaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Category

/-!
# Polarized curves

`PolarizedCurves` is the full subcategory of Polarized on families of relative
dimension at most 1. Equivalently, it parametrizes polarized scheme families
`(X ⟶ S, L)` that are proper, flat, finitely presented, of relative dimension
at most 1, with `L` relatively ample.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.ObjectProperty
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.PolarizedCurves

end AlgebraicGeometry.PolarizedCurves

namespace AlgebraicGeometry

end AlgebraicGeometry
