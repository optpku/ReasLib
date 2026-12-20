/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.VanishingStratum

/-!
# Refinements by vanishing-pattern strata

The vanishing-pattern cells associated to a finite subset of a commutative
ring refine finite constructible partitions of its prime spectrum.
-/

@[expose] public section

open Set Topology

universe u v

namespace PrimeSpectrum

/-- The vanishing-pattern stratification of a subset `E ⊆ A` refines an indexed
family `T` if every nonempty cell `vanishingStratum E' (E \ E')` is contained
in some `T i`. Empty cells are not required to pick an index. -/
def vanishingPatternRefines {A : Type u} [CommRing A] (E : Set A)
    {ι : Type v} (T : ι → Set (PrimeSpectrum A)) : Prop :=
  ∀ ⦃E' : Set A⦄, E' ⊆ E → (vanishingStratum E' (E \ E')).Nonempty →
    ∃ i, vanishingStratum E' (E \ E') ⊆ T i

end PrimeSpectrum
