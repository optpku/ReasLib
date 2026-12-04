/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Formal power series and valuation rings

This module re-exports univariate formal power series, module flatness, and Krull
dimension as measured by chains of prime ideals. It also re-exports valuation
rings, their characterization by total divisibility, and the valuation on the
fraction field of a valuation ring.
-/

@[expose] public section

universe u

namespace PowerSeries

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]

end PowerSeries
