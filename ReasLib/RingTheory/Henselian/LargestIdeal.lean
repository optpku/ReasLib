/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.CrossRefAttribute

/-!
# The largest henselian ideal

The henselian ideals of a commutative ring form a set with a canonical greatest element.  The
underlying ideal is exposed as a concrete supremum; the henselianity and maximality laws are
separate proposition-valued declarations for downstream use.

@stack 0G1S
-/

@[expose] public section

universe u

variable {A : Type u} [CommRing A]

/-- The supremum of all ideals `I` for which `(A, I)` is a henselian pair. -/
@[stacks 0G1S "largest henselian ideal"]
def largestHenselianIdeal : Ideal A :=
  sSup {I : Ideal A | HenselianRing A I}

