/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Maps.OpenQuotient
import StacksCheckRecall

@[expose] public section

open Set Topology

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y} {T : Set Y}

/- Lemma 5.21.6 (1): under a continuous open map, the preimage of a closed nowhere dense set is
closed and nowhere dense. -/

/- Lemma 5.21.6 (2): under a surjective continuous open map, a set is closed and nowhere dense
if and only if its preimage is closed and nowhere dense. -/

