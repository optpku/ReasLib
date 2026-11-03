/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small

/-!
# Presentations of algebraic stacks

A presentation of an algebraic stack `X` over `S` is a smooth groupoid in algebraic
spaces over `S` together with an equivalence from its quotient stack to `X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Presentation

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end Presentation

end AlgebraicGeometry.AlgebraicStack
