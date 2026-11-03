/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.KernelPair.Operations
public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair.Representation

/-! # Representability of algebraic-stack kernel pairs -/

@[expose] public section
open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory
universe u
namespace AlgebraicGeometry.AlgebraicStack
variable {S : Scheme.{u}} {X U : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
