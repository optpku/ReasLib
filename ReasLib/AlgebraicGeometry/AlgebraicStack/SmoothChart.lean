/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteTypePoints
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Induced
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SelfFibreProduct

/-!
# Smooth pointed scheme charts of algebraic stacks

A smooth scheme chart records a finite type point over a stack point and a
representation of the self 2-fibre product with its canonical diagonal.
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
