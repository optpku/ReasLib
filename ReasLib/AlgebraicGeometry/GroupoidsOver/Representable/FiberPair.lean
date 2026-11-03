/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Slice
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# Algebraic-space fiber-pair presheaves

The pair presheaf of a 1-morphism of groupoid fibrations over
`(Sch/S)_fppf` lives on `(Over U)^op`. Transport along `Over.iteratedSliceEquiv`
compares it with the functor of points of an algebraic space over `U.left`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Hom

end CategoryTheory.FiberedCategoryOver.Groupoids.Hom

