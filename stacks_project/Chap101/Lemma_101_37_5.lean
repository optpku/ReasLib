/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversallyClosed.Cancellation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Closed.Points
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Proper.Cancellation
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Lemma 101.37.5 (1): if `f ≫ g` is universally closed and `g` is separated, then
`f` is universally closed. -/

/- In particular, the image of `|X|` in `|Y|` is closed. -/

/- Lemma 101.37.5 (2): if `f ≫ g` is proper and `g` is separated, then `f` is
proper. -/

