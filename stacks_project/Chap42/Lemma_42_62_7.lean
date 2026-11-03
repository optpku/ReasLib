/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Comparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ChowGroup

universe u

/- Lemma 42.62.7: For a quasi-compact smooth scheme over a field with affine diagonal,
the smooth intersection product agrees after tensoring with ℚ with the regular
intersection product on arbitrary rational Chow classes. -/

