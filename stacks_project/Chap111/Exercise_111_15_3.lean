/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Polynomial.PseudoDivision
import StacksCheckRecall

@[expose]
public section

universe u

open Polynomial

/- Exercise 111.15.3: for a commutative ring `R` and `f, g : R[X]` with
`f.natDegree ≤ d`, there exist `N : ℕ` and `q, r : R[X]` such that
`C (f.coeff d) ^ N * g = q * f + r` and `r.degree < d`. -/

/- After scaling by a power of `C (f.coeff d)`, the remainder may be taken
with vanishing coefficients in degrees at least `d`. -/

/- Scaling by a power of the leading coefficient yields a remainder of
degree strictly less than `f.natDegree`. -/

