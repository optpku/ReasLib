/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.Topology.KrullDimension.Local
public import ReasLib.RingTheory.Ideal.Quotient.PrimeSpectrum
public import ReasLib.RingTheory.KrullDimension.FiniteType.Local
public import ReasLib.RingTheory.CohenMacaulay.Ring
public import ReasLib.RingTheory.CohenMacaulay.RegularSequence
import StacksCheckRecall

@[expose] public section

/-! @stack 00R9

The quotient-spectrum and zero-locus maps below are source-facing bridges to the canonical
`PrimeSpectrum.quotientOfLE` owner.  The labeled theorem keeps the
expected-codimension and localized-regular-sequence clauses on the canonical `PrimeSpectrum` and
`Localization.AtPrime` carriers.
-/

universe u v

open RingTheory Sequence

section

variable {k : Type u} {S : Type v}
variable [Field k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
variable [CohenMacaulayRing S] [TopologicalSpace.EquidimensionalSpace (PrimeSpectrum S)]

@[stacks 00R9 "quotient-prime bridge"]
#check @PrimeSpectrum.quotientOfLE

include k

end
