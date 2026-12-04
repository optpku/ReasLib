/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.Koszul.Regularity
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Multiplicity

/-!
# Koszul regularity and Hilbert–Samuel multiplicity imports

This module re-exports the Koszul homology and regularity API for finite sequences.
It also re-exports Hilbert–Samuel multiplicity, defined using the leading
coefficient of the Hilbert–Samuel polynomial multiplied by the factorial of its
degree.
-/

@[expose] public section

open scoped BigOperators

universe u

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Ideal.HilbertSamuel
