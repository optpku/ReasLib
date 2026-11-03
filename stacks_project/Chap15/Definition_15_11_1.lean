/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.Factorization
import StacksCheckRecall

/-!
# Definition 15.11.1

@stack 09XE
-/

@[expose] public section

open Polynomial

universe u

namespace Ideal

variable {A : Type u} [CommRing A]
variable (I : Ideal A) [HenselianRing A I]

-- Definition 15.11.1 (09XE): the canonical owner for a henselian pair `(A, I)` is
-- `HenselianRing A I`.
@[stacks 09XE "Definition 15.11.1 (1)"]
#check (HenselianRing A I : Prop)

-- Definition 15.11.1 (1): the ideal of a henselian pair lies in `Ring.jacobson A`.

-- Definition 15.11.1 (2): monic coprime factorizations modulo the henselian ideal lift to
-- monic factorizations over `A`.

end Ideal
