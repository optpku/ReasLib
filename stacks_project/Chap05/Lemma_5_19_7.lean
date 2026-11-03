/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Maps.Specialization
import StacksCheckRecall

@[expose] public section

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/- Lemma 5.19.7 (1): closed maps lift specializations; the source continuity
assumption is unnecessary for Mathlib's owner. -/
@[stacks 0066 "closed maps lift specializations"]
#check fun {f : X → Y} (hclosed : IsClosedMap f) (_ : Continuous f) ↦
  hclosed.specializingMap

/- Lemma 5.19.7 (2): an open continuous map from a Noetherian quasi-sober
space to a `T₀` space lifts generalizations. -/

