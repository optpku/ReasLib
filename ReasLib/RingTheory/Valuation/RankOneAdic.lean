/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import ReasLib.RingTheory.Topology.WeaklyAdmissible

/-!
# Restricting the valuation of a fraction field

For a valuation domain `A`, `ValuationRing.Adic.valuationRingComap` restricts the
canonical valuation on `FractionRing A` along the algebra map from `A`. The
restricted valuation takes values in the same value group with zero as the
fraction-field valuation.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

namespace ValuationRing.Adic

/-- The fraction-field valuation of a valuation ring, restricted to the ring. -/
abbrev valuationRingComap (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A] :
    Valuation A (ValuationRing.ValueGroup A (FractionRing A)) :=
  (ValuationRing.valuation A (FractionRing A)).comap (algebraMap A (FractionRing A))

end ValuationRing.Adic
