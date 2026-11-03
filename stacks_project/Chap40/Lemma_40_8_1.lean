/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.CohenMacaulayPresentation

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 40.8.1: a flat, locally finitely presented groupoid scheme has an object open
whose endpoint inverse images are the largest Cohen--Macaulay source opens, whose crossed
endpoint restrictions are surjective, and whose restricted groupoid has Cohen--Macaulay,
locally finitely presented source and target maps. -/

