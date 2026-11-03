/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import stacks_project.Chap10.Lemma_10_127_13

/-!
@stack 00R6

Eventually flat stages in a directed local-hom approximation.
-/

@[expose] public section

universe uR uS uM

section

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable {f : R →+* S} [IsLocalHom f]
variable {M : Type uM} [AddCommGroup M] [_root_.Module S M]

namespace DirectedLocalHomApproximation.Module

end DirectedLocalHomApproximation.Module

end
