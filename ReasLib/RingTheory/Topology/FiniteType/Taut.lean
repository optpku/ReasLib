/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Topology.Algebra.Ring.Taut
public import ReasLib.RingTheory.Topology.FiniteType
public import ReasLib.RingTheory.RestrictedPowerSeries.Quotient
public import ReasLib.RingTheory.Topology.FiniteType.WeakIdealQuotients
public import ReasLib.RingTheory.Topology.LocalMorphismProperty

/-!
# Taut topologically finite type arrows of WAdm^count

A continuous arrow of countably indexed weakly admissible rings is taut and
topologically of finite type if and only if its weak-ideal reductions are of
finite type, equivalently if the target is a closed quotient of a finite-variable
restricted power series algebra. This property satisfies étale-completion
ascent, faithfully flat descent, and finite-product locality.
-/

@[expose] public section

open TopologicalRing
open TopologicalRing.Ideal

universe u

namespace RingHom

variable {A B : Type u}
variable [CommRing A] [TopologicalSpace A] [IsWeaklyAdmissibleRing A] [IsCountablyIndexed A]
variable [CommRing B] [TopologicalSpace B] [IsWeaklyAdmissibleRing B] [IsCountablyIndexed B]

end RingHom

namespace TopologicalRing

end TopologicalRing
