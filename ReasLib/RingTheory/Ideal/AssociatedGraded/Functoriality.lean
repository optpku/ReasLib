/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic

/-!
# Functoriality of associated graded objects

This leaf contains the small computation and composition API for the quotient-Rees
associated graded construction for filtered-ring arguments.
-/

@[expose] public section

universe u v w

namespace Ideal.AssociatedGraded

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S]
variable {T : Type w} [CommRing T]
variable {I : Ideal R} {J : Ideal S} {K : Ideal T}

end Ideal.AssociatedGraded

end
