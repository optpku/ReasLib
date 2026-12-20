/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The multiplication-by-two complex over the integers

`Int.MulTwo.shortComplex` consists of multiplication by two on `ℤ` followed by
the quotient map onto its cokernel `ℤ / 2ℤ`. The composite is zero because the
quotient kills the image of multiplication by two.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace Int.MulTwo

/-- The quotient of `ℤ` by the image of multiplication by `2`. -/
abbrev Cokernel := ℤ ⧸ LinearMap.range (LinearMap.mulLeft ℤ (2 : ℤ))

/-- The short complex formed by multiplication by `2` and its range quotient. -/
def shortComplex : ShortComplex (ModuleCat ℤ) :=
  ModuleCat.shortComplexOfCompEqZero (LinearMap.mulLeft ℤ (2 : ℤ))
    (LinearMap.range (LinearMap.mulLeft ℤ (2 : ℤ))).mkQ
    (LinearMap.range_mkQ_comp (LinearMap.mulLeft ℤ (2 : ℤ)))

end Int.MulTwo
