/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# Faithfully flat open quotients of topological ring homomorphisms

A homomorphism has faithfully flat open quotients when its canonical maps modulo
open source ideals and the closures of their extensions are faithfully flat.
-/

@[expose] public section

universe u v

namespace RingHom

variable {A : Type u} {B : Type v}
variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]
variable [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsLinearTopology B B]

namespace FaithfullyFlatOpenQuotients

end FaithfullyFlatOpenQuotients

end RingHom
