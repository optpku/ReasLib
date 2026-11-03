/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.ClosedFiberDimension
import StacksCheckRecall

/-!
# Exercise 111.21.2

Closed-fiber Krull dimension bounds for injective finite-type domain extensions of
the polynomial ring `MvPolynomial (Fin n) k`.
-/

@[expose] public section

universe u v

/- Exercise 111.21.2 (1): if `k` is algebraically closed, `n ≥ 1`, and
`algebraMap (MvPolynomial (Fin n) k) A` is an injective finite-type extension of domains,
writing `d = ringKrullDim A` and `m = idealOfVars (Fin n) k`, one has
`d - 1 ≥ ringKrullDim (A ⧸ mA) ≥ d - n` whenever `A ⧸ mA ≠ 0`. -/

/- Exercise 111.21.2 (2): for each `r < n`, the closed fiber of `fiberDimHom k n r` has
Krull dimension `r`, so every integer in the range of the bounds occurs. -/

/- Exercise 111.21.2 (3): the closed fiber of `unequalComponentsHom` has irreducible components
of unequal Krull dimension. -/

