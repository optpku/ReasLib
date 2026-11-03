/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.FiniteType.Adic
import StacksCheckRecall

@[expose] public section

open TopologicalRing

universe u

variable {A B : Type u}
variable [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
variable [CommRing B] [TopologicalSpace B] [IsAdicStarRing B]

/- Lemma 88.11.1
The eight equivalent finite-type conditions for continuous homomorphisms of
adic rings with finitely generated ideals of definition. -/

