/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Lemma_52_4_1
public import ReasLib.RingTheory.ReesAlgebra.Grading.PowerInclusion
import StacksCheckRecall

@[expose] public section

open scoped BigOperators

universe u

/- Lemma 52.4.2 (1): coefficient maps splitting the inclusion of `I ^ c` determine
a unique graded `A`-algebra map from `reesAlgebra (I ^ c)` to the standard graded
polynomial ring, with the prescribed formula on degree-one elements. -/

/- Lemma 52.4.2 (2): any graded map with the prescribed degree-one formula composes
with evaluation at the generators to the canonical inclusion from `reesAlgebra (I ^ c)`
to `reesAlgebra I`. -/

