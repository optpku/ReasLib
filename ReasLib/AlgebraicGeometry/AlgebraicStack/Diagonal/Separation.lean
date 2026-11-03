/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Separated
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Diagonal.QuasiSeparated
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.LocallySeparated

/-!
# First and second diagonals of morphisms of algebraic stacks

For a morphism of algebraic stacks, the first diagonal `Hom.diagonal f` is
separated, quasi-separated, or locally separated on scheme-slice tests if and
only if the second diagonal `Hom.diagonal (Hom.diagonal f)` is a closed
immersion (equivalently proper, equivalently universally closed), of finite
type (equivalently quasi-compact), or an immersion, respectively.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

end AlgebraicGeometry.Groupoids.Hom
