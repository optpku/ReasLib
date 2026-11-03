/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed.Cancellation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.Range
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.Cancellation
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 67.40.6 (1): if `f ≫ g` is universally closed and `g` is separated then
`f` is universally closed. -/

/- In particular, the image of `|X|` in `|Y|` is closed. -/

/- Lemma 67.40.6 (2): if `f ≫ g` is proper and `g` is separated then `f` is
proper. -/

