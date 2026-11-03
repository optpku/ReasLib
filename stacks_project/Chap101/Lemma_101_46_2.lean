/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Normalization
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Lemma 101.46.2 (1). The absolute normalization morphism of an algebraic stack
satisfying the finite-components condition is integral. -/

/- Lemma 101.46.2 (2). Absolute normalization pulls back to the normalization of
every smooth scheme over the stack, compatibly with the projection to that scheme. -/

