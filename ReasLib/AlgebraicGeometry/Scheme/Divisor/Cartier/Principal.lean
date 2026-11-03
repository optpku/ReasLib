/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.MeromorphicFunctions
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier.Weil

/-!
# Principal Cartier divisors

A nonzero rational function on an integral scheme defines a Cartier divisor through its
meromorphic unit. On a Noetherian integral scheme, its associated Weil divisor is the
principal Weil divisor of the rational function.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]

variable [HasSheafify (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]

end AlgebraicGeometry.Scheme
