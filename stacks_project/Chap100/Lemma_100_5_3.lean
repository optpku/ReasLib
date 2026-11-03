/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Surjective.BaseChange
import StacksCheckRecall

/-!
# Base change of surjective morphisms of algebraic stacks

The base change of a surjective morphism of algebraic stacks is surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

/- Lemma 100.5.3: The base change of a surjective morphism of algebraic stacks
is surjective.

Stacks writes the base change as `Z ×_Y X ⟶ Z`; Lean's chosen projection is
`TwoFibreProduct.snd f g` for a surjective morphism `f : X ⟶ Y` along
`g : Z ⟶ Y`. -/

