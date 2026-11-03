/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.RingTheory.RestrictedPowerSeries.NaiveCotangent
public import ReasLib.RingTheory.Topology.AdicStar
public import ReasLib.RingTheory.Topology.Adic.Hom
public import ReasLib.RingTheory.Topology.FiniteType

/-! # Presentation independence of restricted naive cotangent complexes -/

@[expose] public section

open CategoryTheory
open HomotopyCategory
open TopologicalRing

universe u

namespace Algebra.NaiveCotangent.Restricted

variable {A B : Type u} [CommRing A] [TopologicalSpace A]
variable [CommRing B] [TopologicalSpace B] [Algebra A B]
variable {ι ι' : Type u} [Fintype ι] [Fintype ι']

variable [IsAdicStarRing A] [IsAdicStarRing B]

end Algebra.NaiveCotangent.Restricted
