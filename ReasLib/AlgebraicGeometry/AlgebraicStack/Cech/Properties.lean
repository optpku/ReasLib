/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.CategoryTheory.Fibered.Groupoids.Cech.Simplex

/-! # Algebraicity and finiteness of Čech projections of algebraic stacks -/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids
open scoped Bicategory Simplicial

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {U X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
