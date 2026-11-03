/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.WeightedHilbert
import StacksCheckRecall

/-!
# Hilbert function of k[x, y] with weights 2 and 3

This file records the Hilbert function of `k[x, y]` graded by `deg(x) = 2` and `deg(y) = 3`,
with Euler-Poincaré function `φ(M) = dim_k(M)`, and the fact that this graded module has no
Hilbert polynomial.
-/

@[expose] public section

universe u

open MvPolynomial CategoryTheory.ModuleCat GradedModule

/- Exercise 111.26.8 (1): for a field `k`, writing `A = k` and `B = k[x, y]` graded by
`deg(x) = 2` and `deg(y) = 3`, and taking `φ(M) = dim_k(M)`, the Hilbert function of `B` as a
graded `k`-module is `0` for `n < 0` and `n / 6 + if n % 6 = 1 then 0 else 1` for `n ≥ 0`. -/

/- Exercise 111.26.8 (2): for a field `k`, writing `A = k` and `B = k[x, y]` graded by
`deg(x) = 2` and `deg(y) = 3`, and taking `φ(M) = dim_k(M)`, the graded `k`-module `B` has no
Hilbert polynomial. -/

