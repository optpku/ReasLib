/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.Local.CompletionTor
import StacksCheckRecall

@[expose] public section

/- Proposition 23.9.2 (09QB): for a local homomorphism of Noetherian local
rings, the target is a complete intersection with eventually vanishing Tor
against the source residue field if and only if the source is a complete
intersection and the induced map on completions is a local complete
intersection. -/
universe u v

section

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable (f : A →+* B) [IsLocalHom f]

end

