/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.Invertible.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Monomial units in integer Laurent polynomials

`LaurentPolynomial.monomialUnit` forms a unit of `ℤ[T;T⁻¹]` from an integer
unit and an integer exponent. It multiplies the image of the coefficient
unit under the constant embedding by the corresponding power of the Laurent
variable, whose inverse is the power with the opposite exponent.
-/

@[expose] public section

noncomputable section

open scoped LaurentPolynomial

namespace LaurentPolynomial

/-- The monomial unit `C u * T n` in `(ℤ[T;T⁻¹])ˣ`. -/
def monomialUnit (u : ℤˣ) (n : ℤ) : (ℤ[T;T⁻¹])ˣ :=
  Units.map C.toMonoidHom u * unitOfInvertible (T n)

end LaurentPolynomial
