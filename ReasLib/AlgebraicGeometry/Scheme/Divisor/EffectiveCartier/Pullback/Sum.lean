/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum.Effective

/-!
# Pullbacks of sums of effective Cartier divisors

This file records the compatibility of inverse-image ideal-sheaf data with sums of effective
Cartier divisors.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.IdealSheafData

variable {S S' : Scheme.{u}}

end Scheme.IdealSheafData
end AlgebraicGeometry
