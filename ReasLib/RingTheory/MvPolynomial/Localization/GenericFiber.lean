/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.Localization

@[expose] public section

/-!
# Generic-Fiber Denominators for Multivariate Polynomial Rings

This leaf records how coefficient denominators embed into the denominator
submonoid used for the generic fiber of a multivariate polynomial ring.  The
statements are independent of a finite-variable presentation or a module over
the polynomial ring.

@stack 051T
-/

universe u v

namespace MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A] [IsDomain A]

attribute [local instance] MvPolynomial.algebraMvPolynomial

end MvPolynomial.Localization
