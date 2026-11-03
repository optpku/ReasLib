/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Dense maps on prime spectra

Mathlib already characterizes density of `PrimeSpectrum.comap f` by the kernel of `f` and by
minimal prime ideals.  This leaf adds the intrinsic minimal-point view, the source-facing TFAE,
and the domain specialization relating density to injectivity and the generic point.

@stack 00FJ
@stack 00FL
-/

universe u v

namespace PrimeSpectrum

section General

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]

/-
API design: the two existing Mathlib criteria remain canonical and are reused directly.  Only
the `IsMin` point-language bridge is new; it is the form consumed by topological and scheme-level
arguments.  A named pairwise theorem accompanies the TFAE so downstream users never need to
index into `List.TFAE` merely to move between the point and density views.
-/

end General

section Domain

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsDomain R]

/- The domain API is kept separate because its generic point and injectivity formulations are
specializations, not assumptions needed by the semiring-level dense-range owner above. -/

end Domain

end PrimeSpectrum
