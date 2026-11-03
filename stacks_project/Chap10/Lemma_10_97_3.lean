/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Completion.FaithfullyFlat
import StacksCheckRecall

@[expose] public section

/-!
@stack 00MC

# Faithful flatness of completion
-/

universe u

open IsLocalRing

namespace AdicCompletion

section jacobson

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable (I : Ideal R) (hI : I ≤ Ring.jacobson R)

/- Lemma 10.97.3 (1): completion along an ideal contained in the Jacobson
radical of a Noetherian ring is faithfully flat. -/

end jacobson

section localRing

variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/- Lemma 10.97.3 (2): in particular, completion of a Noetherian local ring
along its maximal ideal is faithfully flat. -/

end localRing
end AdicCompletion

