/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum.Effective

/-!
# Factoring inclusions of effective Cartier divisors

An inclusion of effective Cartier divisors can be factored as a divisor sum.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (D D' : X.IdealSheafData)

end AlgebraicGeometry.Scheme.IdealSheafData
