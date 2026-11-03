/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.DividedPowers.Polynomial.Shift
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.PolynomialPoincare

@[expose] public section

open CategoryTheory DPPolynomial DPPolynomial.Finite DPPolynomial.DeRham
open scoped TensorProduct

universe u

section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J)
variable {M : Type} [AddCommGroup M] [Module B M]
variable (conn : Connection (derivationB A B δ) M)

/- Example 60.25.2 -/

end

/- The extended ideal in a divided-power polynomial algebra. -/

/- Canonical divided powers of polynomial variables. -/

/- Scalar-weighted shift of a divided-power monomial. -/

/- Constant-term identity for the divided-power shift. -/

