/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Glue
import StacksCheckRecall

@[expose] public section

universe u

section

variable {A : Type u} [CommRing A] {I J : Ideal A}
variable (gamma : DividedPowers I) (delta : DividedPowers J)

/- Lemma 23.2.5 (1) (07GQ): divided power structures on two ideals agree on their product. -/

/- Lemma 23.2.5 (2) (07GQ): structures agreeing on the intersection glue uniquely to the
supremum ideal; the canonical structure is explicit convolution data. -/

end

#check @DividedPowers.agreeOnInf
#check @DividedPowers.compatibleOnSup

