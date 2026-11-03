/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Domain
public import ReasLib.RingTheory.MvPolynomial.SquareZero
import StacksCheckRecall

@[expose] public section

/-!
# Remark 10.63.12

The counterexample is the countable specialization of the reusable square-zero
polynomial quotient.  The source entry checks the canonical owner directly;
it does not retain chapter-specific aliases or theorem wrappers.
@stack 05BX
-/

universe u

open MvPolynomial IsLocalRing

section

variable (k : Type u) [Field k]

@[stacks 05BX "countable square-zero polynomial quotient"]
#check (MvPolynomial.SquareZero.Quotient (σ := ℕ) (k := k))

end
