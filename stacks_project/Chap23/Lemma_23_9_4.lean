/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.Local.Completion
import StacksCheckRecall

@[expose] public section

/- Lemma 23.9.4 (tag `09QD`): the regular-sequence kernel condition for a good factorization is
equivalent to the 09QA complete-intersection condition on the induced completion map. -/
universe u v

section

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]
variable {f : A →+* B}
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable (P : RingHom.GoodFactorization f)

end

#check @RingHom.GoodFactorization

#check @RingHom.IsCompleteIntersection
