/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Unramified.BaseChange
import StacksCheckRecall

/-!
# Base change of unramified morphisms of algebraic stacks

A base change of an unramified morphism of algebraic stacks is unramified.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Unramified

/- Lemma 101.36.3: A base change of an unramified morphism is unramified.

Stacks writes the base change as `Y' ×_Y X ⟶ Y'`; the Lean projection is
`TwoFibreProduct.snd f g` of an unramified morphism `f : X ⟶ Y` along a test
morphism `g : Z ⟶ Y`. -/

end AlgebraicGeometry.AlgebraicStack.Unramified
