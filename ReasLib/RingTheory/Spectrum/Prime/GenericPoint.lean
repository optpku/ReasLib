/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Generic points of the prime spectrum

The canonical correspondence between points of a prime spectrum and its
irreducible closed subsets takes a point to the closure of its singleton.
This module identifies the underlying set of the corresponding irreducible
closed subset with that closure.
-/

@[expose] public section

universe u

open Set

variable {R : Type u} [CommSemiring R]

/-- The canonical correspondence sends a prime to the irreducible closed subset given by the
closure of its singleton. -/
theorem PrimeSpectrum.coe_pointsEquivIrreducibleCloseds_apply (p : PrimeSpectrum R) :
    ((OrderDual.ofDual (PrimeSpectrum.pointsEquivIrreducibleCloseds R p) :
      TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R)) : Set (PrimeSpectrum R)) = closure {p} := rfl
