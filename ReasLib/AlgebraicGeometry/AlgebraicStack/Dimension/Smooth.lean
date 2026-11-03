/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiberDimension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeDimension

/-!
# Dimension along smooth morphisms of algebraic stacks

A smooth morphism from an algebraic space to a locally Noetherian algebraic
stack computes the local stack dimension as the difference between the local
source dimension and the relative fibre dimension.
For a smooth morphism of locally Noetherian algebraic stacks, the local source
dimension is the sum of the local image dimension and the relative dimension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
