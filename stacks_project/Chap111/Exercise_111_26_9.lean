/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.Weights23Quotient
import StacksCheckRecall

/-!
# Hilbert function of k[x, y]/(x^2, xy) with weights 2 and 3

This file checks the Hilbert function of `k[x, y] ⧸ (x ^ 2, x * y)` graded by `deg(x) = 2` and
`deg(y) = 3`, with Euler-Poincaré function `φ(M) = dim_k(M)`, and the fact that this graded module
has no Hilbert polynomial.
-/

@[expose] public section

universe u

/- Exercise 111.26.9 (1): the Hilbert function of the weighted quotient. -/

/- Exercise 111.26.9 (2): the weighted quotient has no Hilbert polynomial. -/

