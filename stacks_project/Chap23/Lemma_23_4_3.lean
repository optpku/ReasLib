/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Quotient
import StacksCheckRecall

@[expose] public section

universe u v

section Kernel

variable {A : Type u} [CommRing A] {I : Ideal A}
variable (gamma : DividedPowers I) {B : Type v} [CommRing B] {J : Ideal B}
variable (delta : DividedPowers J) (f : A →+* B)
variable (hf : gamma.IsDPMorphism delta f)

/- Lemma 23.4.3 (1) (07H2): the kernel of a divided-power morphism, intersected with the source
divided-power ideal, is a sub-divided-power ideal. -/
@[stacks 07H2 "(1)"]
#check (DividedPowers.isSubDPIdeal_ker gamma delta hf :
  gamma.IsSubDPIdeal (RingHom.ker f ⊓ I))

end Kernel

section Quotient

variable {A : Type u} [CommRing A] {I : Ideal A}
variable (gamma : DividedPowers I) (a : Ideal A)

/- Lemma 23.4.3 (2) (07H2): preservation of the intersection with an ideal is equivalent to
extension along the quotient map. -/

/- Lemma 23.4.3 (3) (07H2): the same condition is equivalent to the existence of a generating
set stable under all positive divided powers. -/

end Quotient

