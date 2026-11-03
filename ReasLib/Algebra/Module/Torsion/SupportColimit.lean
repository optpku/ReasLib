/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

universe u

namespace Ideal

variable {A : Type u} [CommRing A]

/-- The union of the `J'`-primary components whose vanishing loci agree with that of `J`
after intersection with `PrimeSpectrum.zeroLocus I`. -/
def supportColimit (I J : Ideal A) (M : ModuleCat.{u} A) : Submodule A M :=
  sSup { N | ∃ J' : Ideal A,
    J' ≤ J ∧
      PrimeSpectrum.zeroLocus (J' : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) =
        PrimeSpectrum.zeroLocus (J : Set A) ∩ PrimeSpectrum.zeroLocus (I : Set A) ∧
      N = J'.primaryComponent M }

end Ideal
