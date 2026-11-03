/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.LocalComparison

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 50.18.5: for every point of the upper-left scheme in an open-pullback
commutative square whose right edge is locally quasi-finite and syntomic, there are
compatible open neighborhoods carrying comparison maps in every degree that satisfy
the unit, wedge, and base-change conditions. -/

