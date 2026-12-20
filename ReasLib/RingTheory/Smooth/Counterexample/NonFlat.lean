/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Smooth

/-!
# Augmentation of the rational additive monoid algebra

For a commutative ring `k`, this file defines the augmentation ring homomorphism
from `AddMonoidAlgebra k ℚ` to `k`. It sends every basis monomial to `1`,
so it maps a finite formal sum to the sum of its coefficients.
-/

@[expose] public section

universe u

namespace AddMonoidAlgebra

/-- The augmentation `AddMonoidAlgebra k ℚ →+* k` sending each basis element `single α c`
to the scalar `c`, hence sending `single α 1` to `1`. -/
noncomputable def ratAugmentation (k : Type u) [CommRing k] :
    AddMonoidAlgebra k ℚ →+* k :=
  (lift k k ℚ (1 : Multiplicative ℚ →* k)).toRingHom

end AddMonoidAlgebra

namespace RingHom

end RingHom
