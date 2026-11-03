/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Gerbe.LocalQuotient
import StacksCheckRecall

/-!
# Local classifying presentations of gerbes of algebraic stacks
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicStack
open scoped Bicategory

universe u

/- Lemma 101.28.7: a morphism of algebraic stacks is a gerbe precisely when
an fppf algebraic-space cover of its target makes it a trivial-action quotient
by a flat, locally finitely presented group algebraic space, over that cover. -/

