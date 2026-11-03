/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowMotive.ProjectiveLine

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonoidalCategory

universe u

/- Lemma 45.4.7: in the category of Chow motives over `k`, the motive of `ℙ¹_k`
is isomorphic to the biproduct of the tensor unit and its Tate twist by `-1`. -/

