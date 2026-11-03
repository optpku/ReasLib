/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Tate.PseudoCoherent
import StacksCheckRecall

@[expose] public section

universe u w

section FinitePresentation

variable {R : Type u} {S : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [(algebraMap R S).IsPseudoCoherentRingMap]

/- Lemma 23.6.10 (Tag 0BZ9): a pseudo-coherent ring map admits a finite polynomial presentation
and a Tate resolution with finitely many generators in every degree, without any additional
Noetherian hypothesis. -/

end FinitePresentation

