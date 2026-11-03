/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Polynomial.IntegerValuation
import StacksCheckRecall

@[expose] public section

open Polynomial

universe u

/- Exercise 111.1.8 (1): if `f`, `g`, and `f + g` are nonzero and `ν f ≠ ν g`,
then `ν (f + g) = min (ν f) (ν g)`. -/

/- Exercise 111.1.8 (2): if `f ≠ 0`, then `ν f` is at least the infimum of
`i * ν X` over those degrees `i` in the support of `f`. -/

/- Exercise 111.1.8 (3): if `ν` attains a negative value, then
`ν g = scaledNegDegree (-(ν X)).toNat g` for every nonzero `g`. -/

/- Exercise 111.1.8 (4): if `ν X ≥ 0`, then `{f | f = 0 ∨ 0 < ν f}` is a prime
ideal of `k[X]`. -/

/- Exercise 111.1.8 (5): every such `ν` is either a scaled negative degree
(including the zero map at `n = 0`) or a strictly positive scaled prime
multiplicity. -/

