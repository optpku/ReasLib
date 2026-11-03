/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct

/-!
# Diagonals of finite presentation morphisms of algebraic stacks

The relative 2-diagonal of a locally of finite type morphism of algebraic
stacks is locally of finite presentation. Under quasi-separatedness, the
diagonal is of finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace LocallyOfFinitePresentation

end LocallyOfFinitePresentation

namespace FinitePresentation

end FinitePresentation

end AlgebraicGeometry.AlgebraicStack
