/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Lift.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtalePrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit

/-!
# Étale-local comparison of smooth lifts along a thickening

Two smooth cartesian lifts across a thickening of algebraic stacks admit an
étale-local comparison compatible with their common restriction.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack Limits Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Lift

variable {S : Scheme.{u}}

variable {X X' : GroupoidsOver S}
variable {W W' W'' : AlgebraicSpace S}

variable {iX : X ⟶ X'}
variable {i : W ⟶ W'} {i'' : W ⟶ W''}

end AlgebraicGeometry.AlgebraicStack.Lift
