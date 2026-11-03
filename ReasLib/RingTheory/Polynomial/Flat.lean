/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Flatness of Polynomial Coefficient Maps

This leaf records that changing coefficients preserves flatness for
multivariate polynomial rings.  The primary API is stated for a bare ring
homomorphism, so it does not depend on a chosen algebra presentation; an
algebra-map specialization is provided for the common coefficient-extension
case.
-/

@[expose] public section

universe u v w x

namespace RingHom.Flat

end RingHom.Flat

namespace MvPolynomial

end MvPolynomial
