/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# Laurent polynomials

This module re-exports the theory of Laurent polynomials, whose finite sums
allow integer exponents, together with degree results for units of ordinary
polynomial rings. Over an integral domain, an ordinary polynomial is a unit
exactly when it is a constant with unit coefficient.
-/

@[expose] public section

universe u

open scoped LaurentPolynomial Polynomial

namespace LaurentPolynomial

end LaurentPolynomial
