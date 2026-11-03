/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.FiniteType.Taut
import StacksCheckRecall

@[expose] public section

open TopologicalRing

universe u

variable {A B : Type u}
variable [CommRing A] [TopologicalSpace A] [IsWeaklyAdmissibleRing A] [IsCountablyIndexed A]
variable [CommRing B] [TopologicalSpace B] [IsWeaklyAdmissibleRing B] [IsCountablyIndexed B]

/- Lemma 87.29.6 (1): The four conditions for a continuous arrow of countably
indexed weakly admissible rings are equivalent. -/

/- Lemma 87.29.6 (2): These equivalent conditions satisfy all three locality
axioms for arrows of countably indexed weakly admissible rings. -/

