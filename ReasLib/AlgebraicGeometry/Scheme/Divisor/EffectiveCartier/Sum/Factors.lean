/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum
public import ReasLib.RingTheory.Ideal.RegularProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Effective Cartier factors of a divisor sum

This file owns the converse to closure under sums: if a product ideal defines an effective
Cartier divisor, then both factors are effective Cartier divisors and the divisor is their sum.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (D Z Y : X.IdealSheafData)

namespace Scheme.IdealSheafData

end Scheme.IdealSheafData

end AlgebraicGeometry
