/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat.BaseChange
import StacksCheckRecall

/-!
# Base change of flat morphisms of algebraic stacks

The base change of a flat morphism of algebraic stacks by any morphism of
algebraic stacks is flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Flat

/- Lemma 101.25.3: A base change of a flat morphism of algebraic stacks is
flat.

Stacks writes the base change as `Y' ×_Y X ⟶ Y'`; the Lean projection is
`TwoFibreProduct.snd f g`. -/

end AlgebraicGeometry.AlgebraicStack.Flat
