/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maximal spectra of quotient rings

Maximal ideals pull back along a surjective ring map.  The resulting injection is the reusable
finiteness interface behind quotient-ring reductions; the quotient specialization is kept as a
small corollary rather than hiding the map in a local construction.
-/

@[expose] public section

universe u v

namespace MaximalSpectrum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Pull back a maximal point along a surjective ring homomorphism. -/
@[stacks 03C1 "maximal-spectrum comap along a quotient map"]
def comapOfSurjective (f : R →+* S) (hf : Function.Surjective f) :
    MaximalSpectrum S → MaximalSpectrum R :=
  fun x ↦ ⟨Ideal.comap f x.asIdeal, Ideal.comap_isMaximal_of_surjective f hf⟩

end MaximalSpectrum
