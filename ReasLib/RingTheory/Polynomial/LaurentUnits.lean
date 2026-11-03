/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.Invertible.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section

open scoped LaurentPolynomial

namespace LaurentPolynomial

/-- The monomial unit `C u * T n` in `(ℤ[T;T⁻¹])ˣ`. -/
def monomialUnit (u : ℤˣ) (n : ℤ) : (ℤ[T;T⁻¹])ˣ :=
  Units.map C.toMonoidHom u * unitOfInvertible (T n)

end LaurentPolynomial
