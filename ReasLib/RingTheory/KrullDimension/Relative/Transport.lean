/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.KrullDimension.Relative

@[expose] public section

/-!
# Transport for relative dimension

This leaf compares relative dimension with raw fibers of prime spectra and transports it under
open spectral embeddings, algebra equivalences, and localizations away from one element.
-/

noncomputable section

universe u v w

section

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]

namespace RelativeDimensionAtLELocus

end RelativeDimensionAtLELocus

end
