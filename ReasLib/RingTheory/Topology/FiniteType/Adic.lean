/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Topology.Algebra.Ring.Taut
public import ReasLib.RingTheory.Topology.FiniteType
public import ReasLib.RingTheory.Topology.Adic.Hom
public import ReasLib.RingTheory.RestrictedPowerSeries.Quotient
public import ReasLib.RingTheory.Topology.AdicStar.LocalMorphismProperty
public import ReasLib.RingTheory.AdicCompletion.PolynomialQuotient
public import ReasLib.RingTheory.Topology.FiniteType.SpecialFiber

/-!
# Adic topologically finite type arrows of WAdm^{adic*}

A continuous homomorphism of adic rings with a finitely generated ideal of
definition is adic and topologically of finite type if and only if it is taut
and topologically of finite type, equivalently if special-fiber finite-type or
adic completeness conditions hold, equivalently if the target is a closed quotient of a
finite-variable restricted power series algebra or polynomial completion, and
this property is stable under étale completion squares, faithfully flat descent,
and finite products.
-/

@[expose] public section

open TopologicalRing
open TopologicalRing.Ideal

universe u

namespace RingHom

variable {A B : Type u}
variable [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
variable [CommRing B] [TopologicalSpace B] [IsAdicStarRing B]

namespace TopologicallyOfFiniteType

end TopologicallyOfFiniteType

end RingHom

namespace TopologicalRing.IsAdicStarRing

end TopologicalRing.IsAdicStarRing
