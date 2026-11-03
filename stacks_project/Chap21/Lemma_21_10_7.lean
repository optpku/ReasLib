/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.AcyclicIntersections
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

/- Lemma 21.10.7 (Tag 03F7): if all positive-degree cohomology objects vanish on the iterated
Čech intersections of a covering family, the normalized positive-degree Čech-to-site comparison
is an isomorphism. -/

@[stacks 03F7 "acyclic intersections for a Cech covering"]
#check @CategoryTheory.HasAcyclicCechIntersections

