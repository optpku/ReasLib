/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom

/-!
# Restriction of comparisons of algebraic-space lifts

Comparisons over a common algebraic space restrict to inverse images by whiskering
and canonical composition transports for the associated groupoid fibrations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Bicategory FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Lift

variable {S : Scheme.{u}}

variable {X X' : GroupoidsOver S}
variable {W W' W'' : AlgebraicSpace S}

variable {iX : X ⟶ X'}
variable {i : W ⟶ W'} {i'' : W ⟶ W''}

section InverseImage

variable {U : AlgebraicSpace S} {f' : U ⟶ W'} {f'' : U ⟶ W''}

end InverseImage

end AlgebraicGeometry.AlgebraicStack.Lift
