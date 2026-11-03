/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Shrinking.Tuplewise
import StacksCheckRecall

@[expose] public section

open Set TopologicalSpace

universe u v w

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {ι : Type v}

namespace TopologicalSpace.IsOpenCover

#check TopologicalSpace.IsTuplewiseShrinkingRefinement

/- Lemma 5.13.5: a compact Hausdorff open cover admits a shrinking refinement
whose realized `(p + 1)`-fold intersections are subordinate to prescribed covers
of the corresponding intersections of the original cover. -/

end TopologicalSpace.IsOpenCover
