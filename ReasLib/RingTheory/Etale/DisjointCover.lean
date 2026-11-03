/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Sets.OpenCover
public import ReasLib.RingTheory.Etale.IdempotentLift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Etale-local lifting of disjoint spectral covers

@stack 07LZ

Finite disjoint open covers of the spectrum of a quotient lift after an etale base change which
does not alter that quotient.
-/

@[expose] public section

open PrimeSpectrum Set TopologicalSpace

universe u v

namespace Algebra

variable {A : Type u} [CommRing A]
variable {ι : Type v} [Finite ι]

end Algebra
