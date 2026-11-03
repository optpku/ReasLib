/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyQuasiFinite.BaseChange
import StacksCheckRecall

/-!
# Base change of locally quasi-finite morphisms of algebraic stacks

A base change of a locally quasi-finite morphism of algebraic stacks is
locally quasi-finite.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

/- Lemma 101.23.3: A base change of a locally quasi-finite morphism is
locally quasi-finite.

Stacks writes the base change as `Y' ×_Y X ⟶ Y'`; the Lean projection is
`TwoFibreProduct.snd f g` of a locally quasi-finite morphism `f : X ⟶ Y`
along a test morphism `g : Z ⟶ Y`. -/

