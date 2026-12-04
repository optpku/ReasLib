/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.HilbertSamuel.Annihilator

/-!
# Hilbert–Samuel polynomial and multiplicity imports

This module re-exports the Hilbert–Samuel polynomial and multiplicity API through
`ReasLib.RingTheory.Ideal.HilbertSamuel.Annihilator`. The same import provides
results on module Krull dimension, annihilators, support, and finite length.
-/

@[expose] public section

universe u v

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Ideal.HilbertSamuel
