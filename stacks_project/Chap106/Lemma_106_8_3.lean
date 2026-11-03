/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FormallySmooth.BaseChange
import StacksCheckRecall

/-!
# Base change of formally smooth morphisms of algebraic stacks

The base change of a formally smooth morphism of algebraic stacks by any
morphism of algebraic stacks is formally smooth.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 106.8.3. The base change of a formally smooth morphism of algebraic
stacks by any morphism of algebraic stacks is formally smooth.

Stacks writes the base change as `X ×_Y Z ⟶ Z`; the Lean projection is
`TwoFibreProduct.snd f g`. -/

/- Formally smooth morphisms of algebraic stacks remain formally smooth along
the second projection of any bilimit `PseudoPullbackCone`. -/

end AlgebraicGeometry.AlgebraicStack
