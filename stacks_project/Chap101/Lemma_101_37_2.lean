/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Proper.BaseChange
import StacksCheckRecall

/-!
# Base change of proper morphisms of algebraic stacks

A base change of a proper morphism of algebraic stacks is proper.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Proper

/- Lemma 101.37.2: A base change of a proper morphism is proper.

Stacks writes the base change as `Y' ×_Y X ⟶ Y'`; the Lean projection is
`TwoFibreProduct.snd f g` of a proper morphism `f : X ⟶ Y` along a test
morphism `g : Z ⟶ Y`. -/

end AlgebraicGeometry.AlgebraicStack.Proper
