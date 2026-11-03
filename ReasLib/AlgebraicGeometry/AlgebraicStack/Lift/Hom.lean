/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

/-!
# Diagram data for morphisms of lifts of algebraic stacks

Two algebraic-space maps `(f, f')` form a diagram over `W` when `f` is over
`W` and `f'` restricts to `f`. A 2-isomorphism makes the right triangle
over `X'` commute.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Lift

variable {S : Scheme.{u}} {X' : GroupoidsOver S}

namespace Hom

variable  {W U U' V V' : AlgebraicSpace S}
variable {a : U ⟶ W} {i : U ⟶ U'} 

end Hom

end AlgebraicGeometry.AlgebraicStack.Lift
