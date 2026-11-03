/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Locus

/-!
# Closed subsets of flatness loci

Containment of a Zariski closed subset in a flatness locus and the corresponding pointwise
flatness condition.
-/

@[expose] public section

open PrimeSpectrum

universe u v w

namespace Ideal

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

end Ideal
