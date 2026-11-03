/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Fiber
public import ReasLib.Topology.KrullDimension.Equidimensional

@[expose] public section

/-!
# Fibers over valuation rings

This leaf records the dimension comparison between the closed and generic
residue-field fibers of a finite-type domain over a valuation ring.
-/

noncomputable section

open TopologicalSpace IsLocalRing

universe u v

namespace ValuationRing.SpecialFiber

variable {R : Type u} {S : Type v}
variable [CommRing R] [IsDomain R] [ValuationRing R]
variable [CommRing S] [IsDomain S] [Algebra R S] [Algebra.FiniteType R S]

end ValuationRing.SpecialFiber
