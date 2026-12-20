/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Linear projection of a plane hypersurface

For a bivariate polynomial `f` over a commutative ring `k`, the quotient by `(f)`
is the coordinate ring of the plane hypersurface cut out by `f`.
`MvPolynomial.linearFormAeval` is the pullback from the affine line for the
projection given by a linear form. It evaluates a univariate polynomial at the
class of `α * X 0 + β * X 1` in that quotient. The lemma
`MvPolynomial.linearFormAeval_X` identifies the image of the univariate variable.
-/

@[expose] public section

universe u

noncomputable section

namespace MvPolynomial

/-- The `k`-algebra map `Polynomial k →ₐ[k] MvPolynomial (Fin 2) k ⧸ Ideal.span {f}`
sending `Polynomial.X` to the class of `C α * X 0 + C β * X 1`. -/
def linearFormAeval {k : Type u} [CommRing k] (f : MvPolynomial (Fin 2) k) (α β : k) :
    Polynomial k →ₐ[k] MvPolynomial (Fin 2) k ⧸ Ideal.span {f} :=
  Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {f}) (C α * X 0 + C β * X 1))

/-- `linearFormAeval f α β` sends `Polynomial.X` to the class of `C α * X 0 + C β * X 1`. -/
theorem linearFormAeval_X {k : Type u} [CommRing k] (f : MvPolynomial (Fin 2) k) (α β : k) :
    linearFormAeval f α β Polynomial.X =
      Ideal.Quotient.mk (Ideal.span {f}) (C α * X 0 + C β * X 1) := by
  unfold linearFormAeval
  exact Polynomial.aeval_X _

end MvPolynomial
