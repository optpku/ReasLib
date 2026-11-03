/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.FiniteType.Admissible
import StacksCheckRecall

@[expose] public section

open TopologicalRing
open TopologicalRing.Ideal

universe u

section

variable {B A : Type u} [CommRing B] [TopologicalSpace B]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

end

section

variable {A B : Type u}
variable [CommRing A] [TopologicalSpace A] [IsWeaklyAdmissibleRing A] [IsCountablyIndexed A]
variable [CommRing B] [TopologicalSpace B] [IsAdmissibleRing B] [IsCountablyIndexed B]

/- Lemma 87.29.7: For an admissible source, the four equivalent conditions for a
continuous arrow of countably indexed weakly admissible rings are also equivalent
to tautness and finite type on some ideal-of-definition quotient, whose target
ideal is the closure of the extended source ideal. -/

end
