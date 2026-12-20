/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The univariate cusp subalgebra

This file records the subalgebra `k[X ^ 2, X ^ 3]` of the polynomial ring `k[X]`.
-/

@[expose] public section

noncomputable section

universe u

namespace Polynomial

/-- The subalgebra `k[X ^ 2, X ^ 3]` of the polynomial ring `k[X]`. -/
def cuspSubalgebra (k : Type u) [CommRing k] : Subalgebra k (Polynomial k) :=
  Algebra.adjoin k ({X ^ 2, X ^ 3} : Set (Polynomial k))

namespace Cusp

end Cusp

end Polynomial
