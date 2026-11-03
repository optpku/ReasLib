/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversalHomeomorphism.BaseChange
import StacksCheckRecall

/-!
# Base change of universal homeomorphisms of algebraic stacks

The base change of a universal homeomorphism of algebraic stacks by any
morphism of algebraic stacks is a universal homeomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.15.3: The base change of a universal homeomorphism of algebraic
stacks by any morphism of algebraic stacks is a universal homeomorphism.

Stacks writes the base change as `Z ×_Y X ⟶ Z`; the Lean projection is
`TwoFibreProduct.snd f g`. -/

end AlgebraicGeometry.AlgebraicStack
