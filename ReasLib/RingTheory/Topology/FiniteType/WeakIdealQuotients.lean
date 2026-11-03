/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import ReasLib.Topology.Algebra.Ring.FaithfullyFlatOpenQuotients

/-!
# Finite type on weak-ideal quotients

A homomorphism `φ : B →+* A` is of finite type on weak-ideal quotients when each
induced map `B ⧸ J →+* A ⧸ (Ideal.map φ J).closure` is of finite type, for every
weak ideal of definition `J` of `B`, or along some cofinal family of such ideals.
-/

@[expose] public section

universe u

open TopologicalRing
open TopologicalRing.Ideal

namespace RingHom

variable {B A : Type u} [CommRing B] [TopologicalSpace B]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

namespace IsFiniteTypeOnWeakIdealQuotients

end IsFiniteTypeOnWeakIdealQuotients

namespace IsFiniteTypeOnCofinalWeakIdealQuotients

end IsFiniteTypeOnCofinalWeakIdealQuotients

namespace IsFiniteTypeOnSomeIdealOfDefinition

end IsFiniteTypeOnSomeIdealOfDefinition

end RingHom

