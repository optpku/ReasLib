/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Polynomial.Numerical
public import ReasLib.RingTheory.Polynomial.Evaluation
public import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Tactic.CrossRefAttribute

/-!
# Polynomial representatives of numerical polynomials

This neutral leaf converts an integer-indexed binomial-basis expansion to an ordinary polynomial
over a characteristic-zero field.  Rational Hilbert--Samuel uses are specializations and do not
own the representative construction.
-/

@[expose] public section

universe u

namespace IsNumericalPolynomial

end IsNumericalPolynomial
