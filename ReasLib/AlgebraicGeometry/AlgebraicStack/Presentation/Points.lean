/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Comparison

/-!
# Points of a presentation of an algebraic stack

A presentation `X = [U / R]` of an algebraic stack induces a pair map
`|R| → |U| × |U|` whose image is an equivalence relation on `|U|`. The space of
points `|X|` is the quotient of `|U|` by that relation, equivalently the quotient
of `|U|` by the kernel of the atlas map `|U| → |X|`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Presentation

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end AlgebraicGeometry.AlgebraicStack.Presentation
