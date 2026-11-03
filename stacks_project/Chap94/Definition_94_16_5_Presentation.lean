/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap94.Definition_94_12_1_AlgebraicStack
public import stacks_project.Chap94.Definition_94_16_4_Smooth
public import stacks_project.Chap94.Definition_94_16_5_Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Presentation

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

end Presentation

end AlgebraicGeometry.AlgebraicStack
