/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.HenselianFraction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.Prime
public import Mathlib.RingTheory.OrderOfVanishing.Basic

/-! # Orders of rational units along prime divisors -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable [hN : IsLocallyNoetherian X] 

namespace PrimeDivisor

end PrimeDivisor

end AlgebraicGeometry.AlgebraicSpace
