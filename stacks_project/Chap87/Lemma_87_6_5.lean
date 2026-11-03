/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.Adic.Taut
import StacksCheckRecall

/-!
# Lemma 87.6.5

A continuous taut homomorphism from a pre-adic ring with a finitely generated
ideal of definition into a complete linearly topologized ring is adic, and the
target is adic with a finitely generated ideal of definition.
-/

@[expose] public section

universe u v

open TopologicalRing

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A] [IsPreadicRing A]
variable [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]
variable [T2Space B] [@CompleteSpace B (IsTopologicalAddGroup.rightUniformSpace B)]

/- Lemma 87.6.5 (1): Let `φ : A →+* B` be a continuous homomorphism of linearly
topologized rings. If `φ` is taut, `A` is pre-adic and has a finitely generated
ideal of definition, and `B` is complete, then `B` is adic. -/

/- Lemma 87.6.5 (2): Let `φ : A →+* B` be a continuous homomorphism of linearly
topologized rings. If `φ` is taut, `A` is pre-adic and has a finitely generated
ideal of definition, and `B` is complete, then `B` has a finitely generated
ideal of definition. -/

/- Lemma 87.6.5 (3): Let `φ : A →+* B` be a continuous homomorphism of linearly
topologized rings. If `φ` is taut, `A` is pre-adic and has a finitely generated
ideal of definition, and `B` is complete, then `φ` is adic. -/

