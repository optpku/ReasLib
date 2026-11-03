/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Surjective.Descent
import StacksCheckRecall

/-!
# Descent of surjectivity along a 2-fibre product of algebraic stacks

If the base change of a morphism of algebraic stacks along a surjective
morphism is surjective, then the original morphism is surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

open AlgebraicGeometry.AlgebraicStack

/- Lemma 100.5.4: Let `f : X ⟶ Y` be a morphism of algebraic stacks. Let
`g : Z ⟶ Y` be a surjective morphism of algebraic stacks. If the base change
`TwoFibreProduct.snd f g` of `f` is surjective, then `f` is surjective.

Stacks writes the base change as `Y' ×_Y X ⟶ Y'`; Lean's chosen projection is
`TwoFibreProduct.snd f g` for `f : X ⟶ Y` along `g : Z ⟶ Y`. -/

/- After base change along a surjective morphism of algebraic stacks, the
original morphism is surjective if and only if `TwoFibreProduct.snd f g` is
surjective. -/

