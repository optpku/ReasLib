/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.Prime
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.HenselianFraction

/-! # Henselian local rings at generic points of prime divisors -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable [h_locallyNoetherian : IsLocallyNoetherian X] 

end AlgebraicGeometry.AlgebraicSpace
