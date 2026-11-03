/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.RingTheory.RestrictedPowerSeries
public import ReasLib.RingTheory.Ideal.RigClosed
public import ReasLib.RingTheory.Regular.RingMap

/-!
# Regularity of restricted power series over rig-closed primes
-/

@[expose] public section

universe u

open scoped TensorProduct

namespace RestrictedPowerSeries

variable {A : Type u} [CommRing A] [TopologicalSpace A]
  [TopologicalRing.IsAdicRing A] [IsNoetherianRing A]

end RestrictedPowerSeries
