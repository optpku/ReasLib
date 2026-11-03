/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.ConnectedComponents.Generalization
public import ReasLib.RingTheory.Spectrum.Prime.ConnectedComponents
import StacksCheckRecall

@[expose] public section

universe u

/- Exercise 111.6.28 (1): if `T` is a connected component of `Spec(A)`, equivalently
`T = connectedComponent x` for some `x` or `Maximal IsConnected T`, then `T` is
`StableUnderGeneralization`. -/

/- Exercise 111.6.28 (2): if `A` is an `IsNoetherianRing` and `T` is a connected component of
`Spec(A)`, equivalently `T = connectedComponent x` or `Maximal IsConnected T`, then `T` is open
in `PrimeSpectrum A`. -/

/- Exercise 111.6.28 (3): connected components of `Spec(ℕ → ZMod 2)` need not be open; this
spectrum consists of infinitely many closed points. -/

