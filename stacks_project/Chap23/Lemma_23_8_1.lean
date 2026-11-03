/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.CompleteLocal
import StacksCheckRecall

@[expose] public section

/- Lemma 23.8.1 (09PZ): for a Noetherian complete local ring, one regular-local presentation has
regular-sequence kernel if and only if every regular-local presentation does. -/
universe u

section

variable {A : Type u} [CommRing A] [IsCompleteLocalRing A] [IsNoetherianRing A]

end

