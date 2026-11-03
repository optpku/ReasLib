/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differences of relative effective Cartier divisors

This file owns the relative effectivity of the divisor left after cancelling one relative
effective Cartier divisor from another.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

open Scheme.IdealSheafData

variable {X S : Scheme.{u}}

namespace IsRelativeEffectiveCartierDivisor

end IsRelativeEffectiveCartierDivisor

end AlgebraicGeometry
