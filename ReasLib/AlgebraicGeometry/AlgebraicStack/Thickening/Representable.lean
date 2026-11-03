/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversalHomeomorphism

/-!
# Comparison of thickenings of algebraic stacks

A thickening of algebraic stacks is equivalent to a morphism representable by
algebraic spaces that is a thickening on scheme-slice representing morphisms.
Such a morphism is a universal homeomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsThickening

end AlgebraicGeometry.AlgebraicStack.IsThickening
