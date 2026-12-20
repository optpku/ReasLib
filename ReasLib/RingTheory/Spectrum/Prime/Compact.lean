/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.Topology.Compactness.Basic

/-!
# Quasi-compactness of the prime spectrum

`PrimeSpectrum.isQuasiCompact` shows that every Zariski-open cover of the prime
spectrum of a commutative semiring has a finite subcover. It uses the compactness
of the whole spectrum supplied by Mathlib's Zariski topology.
-/

@[expose] public section

universe u

namespace PrimeSpectrum

/-- The prime spectrum of a commutative semiring is quasi-compact in the Zariski topology. -/
theorem isQuasiCompact (R : Type u) [CommSemiring R] :
    TopologicalSpace.IsQuasiCompact (PrimeSpectrum R) := by
  exact isCompact_univ

end PrimeSpectrum
