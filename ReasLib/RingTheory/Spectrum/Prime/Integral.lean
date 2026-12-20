/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Lying over for integral algebras

For a faithful integral `R`-algebra `S`, every prime ideal of `R` is the
contraction of some prime ideal of `S`. Thus the map from the prime spectrum
of `S` to that of `R` is surjective. This module exposes the result as
`PrimeSpectrum.comap_surjective_of_integral`.
-/

@[expose] public section

universe u v

namespace PrimeSpectrum

/-- The map on prime spectra induced by a faithful integral algebra is surjective. -/
theorem comap_surjective_of_integral (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [FaithfulSMul R S] :
    Function.Surjective (comap (algebraMap R S)) :=
  Algebra.IsIntegral.comap_surjective R S

end PrimeSpectrum
