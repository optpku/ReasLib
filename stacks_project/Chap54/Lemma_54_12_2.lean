/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.QuadraticIdeal
import StacksCheckRecall

@[expose] public section

open MvPolynomial

universe u

/- Lemma 54.12.2: if a nonzero quadratic polynomial in `κ[x, y]` belongs to the
square of an ideal of colength greater than one, then it is a scalar multiple of
the square of an affine-linear polynomial. -/

