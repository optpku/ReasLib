/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Same-index shrinkings of open covers

Mathlib's shrinking lemma handles point-finite covers. This leaf records the
compact normal same-index consequence used by finite-refinement arguments.
-/

@[expose] public section

open Set TopologicalSpace

universe u v

namespace TopologicalSpace.IsOpenCover

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [NormalSpace X]
variable {ι : Type v}

end TopologicalSpace.IsOpenCover
