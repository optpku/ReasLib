/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Jacobson.Ideal
import StacksCheckRecall

/-!
# Jacobson radical criterion

@stack 0AME
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)

/- Lemma 10.19.1 (1): Stacks `0AME` characterizes the ideals contained in
`Ring.jacobson R` by the units in `1 + I`. -/

variable (hI : I ≤ Ring.jacobson R) {x : R}

/- Lemma 10.19.1 (2): under the equivalent conditions above, a unit modulo `I` is already a
unit in `R`. -/

end Ideal
