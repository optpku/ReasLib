/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.DividedPowers.TorsionFree

@[expose] public section

universe u

section Factorial

variable {A : Type u} [CommRing A] {I : Ideal A}
variable (hI : DividedPowers I) (n : ℕ+) (x : I)

/- Lemma 23.2.2 (1) (07GM): divided powers satisfy the factorial formula. -/

end Factorial

section TorsionFree

variable {A : Type u} [CommRing A] [Module.IsTorsionFree ℤ A]
variable (I : Ideal A)

/- Lemma 23.2.2 (2) (07GM): an ideal in a `ℤ`-torsion-free ring carries at
most one divided-power structure. -/

variable (gamma : ℕ+ → I → I)

/- Lemma 23.2.2 (3) (07GM): the factorial identities characterize the unique
divided-power structure inducing a chosen family of operations. -/

/- Lemma 23.2.2 (4) (07GM): divided powers exist exactly when a generating
set satisfies the factorial divisibility criterion. -/

end TorsionFree

