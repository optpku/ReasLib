/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.Topology.ClosedPoints

/-!
# Punctured spectra without closed points

The specialization-chain criterion is separated from the existence theorem,
so other examples can reuse the same topological argument.
-/

@[expose] public section

open AlgebraicGeometry PrimeSpectrum IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable (R : Type u) [CommRing R] [IsLocalRing R]

end AlgebraicGeometry.PuncturedSpectrum
