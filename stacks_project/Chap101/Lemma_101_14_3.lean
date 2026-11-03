/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversallyInjective.BaseChange
import StacksCheckRecall

/-!
# Base change of universally injective morphisms of algebraic stacks

The base change of a universally injective morphism of algebraic stacks by any
morphism of algebraic stacks is universally injective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

/- Lemma 101.14.3: The base change of a universally injective morphism of algebraic
stacks by any morphism of algebraic stacks is universally injective.

Stacks writes the base change as `Z ×_Y X ⟶ Z`; the Lean projection is
`TwoFibreProduct.snd f g`. -/

