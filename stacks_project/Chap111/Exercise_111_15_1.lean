/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.AlgebraicSet
import StacksCheckRecall

@[expose]
public section

universe u

namespace MvPolynomial

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

/- Exercise 111.15.1: an algebraic set in affine `n`-space over an algebraically
closed field can always be written as the zero locus of finitely many
polynomials. -/

/- An algebraic set in affine `n`-space is the zero locus of the ideal spanned by
finitely many polynomials. -/

end MvPolynomial
