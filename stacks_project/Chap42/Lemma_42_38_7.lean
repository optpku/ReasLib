/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.FixedRank
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 42.38.7: Intersecting with the `i`th Chern class of every pullback of a
rank-`r` finite locally free module defines a degree-`i` bivariant Chow class. -/

