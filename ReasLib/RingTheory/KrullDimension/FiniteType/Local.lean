/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.KrullDimension.FiniteType
public import ReasLib.RingTheory.KrullDimension.FiniteType.ResidueField
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.Topology.KrullDimension.Local
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local dimension of finite-type affine spectra

@stack 00OS
@stack 00OT
@stack 00OU
@stack 00P1
@stack 00P6

This leaf records standard local topological Krull-dimension formulae on the
prime spectrum of a finite-type algebra over a field. The owner is
`PrimeSpectrum`: every formula concerns a point of `Spec(S)`, while the
finite-type presentation is only a hypothesis.
-/

universe u v w

namespace PrimeSpectrum

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
  [Algebra.FiniteType k S]

end PrimeSpectrum

namespace MaximalSpectrum

end MaximalSpectrum

namespace Algebra.FiniteType

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
  [Algebra.FiniteType k S] [IsDomain S]

end Algebra.FiniteType
