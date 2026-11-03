/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RestrictedPowerSeries.Adic
public import ReasLib.RingTheory.Ideal.RigClosed
public import ReasLib.RingTheory.AdicCompletion.AtPrime

/-!
# Completed local maps at rig-closed primes of restricted power series
-/

@[expose] public section

universe u

namespace RestrictedPowerSeries

variable {A : Type u} [CommRing A] [TopologicalSpace A]
  [TopologicalRing.IsAdicRing A] [IsNoetherianRing A]

end RestrictedPowerSeries
