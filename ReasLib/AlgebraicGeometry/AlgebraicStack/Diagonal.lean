/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Diagonal.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

/-!
# Fibre squares of Isom sheaves along diagonals

For a morphism of algebraic stacks, the 2-fibre product of the diagonal
against a 2-Yoneda triple `(x, x', α)` is cartesian as a square of sheaves
over `T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open FiberedCategoryOver.Groupoids
open CategoryTheory.FiberedCategoryOver.Groupoids.Hom.diagonal
open CategoryTheory.Limits
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
