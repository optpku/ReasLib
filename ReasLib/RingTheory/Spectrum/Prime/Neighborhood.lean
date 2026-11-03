/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Constructible.Neighborhood
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Open subsets of prime spectra

This file specializes the irreducible-closed openness criterion to closures of
points in a prime spectrum.  The result applies to any subset stable under
generalization, independently of regularity conditions.

@stack 07P8
-/

universe u

open PrimeSpectrum
open scoped PrimeSpectrum

namespace PrimeSpectrum

end PrimeSpectrum
