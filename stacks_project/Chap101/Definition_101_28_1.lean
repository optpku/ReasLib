/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Gerbe
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Definition 101.28.1 (1): a morphism `f : X ⟶ Y` of algebraic stacks makes
`X` a gerbe over `Y` when `f` is a gerbe morphism of stacks in groupoids over
`(Sch/S)_fppf`. -/

/- Definition 101.28.1 (2): an algebraic stack `X` is a gerbe if there exists a
morphism `X ⟶ A.toGroupoids` to an algebraic space which turns `X` into a
gerbe over that space. -/

