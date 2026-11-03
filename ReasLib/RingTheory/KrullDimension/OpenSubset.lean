/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Infinite open subsets of a local spectrum

This leaf owns the spectrum-level statement used by the Chapter 10 argument.  The open is kept as
the bundled `TopologicalSpace.Opens` object, while the conclusion deliberately exposes its point
set for direct use with `Set.Infinite`.
-/

@[expose] public section

universe u

open TopologicalSpace

namespace PrimeSpectrum

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]

end PrimeSpectrum
