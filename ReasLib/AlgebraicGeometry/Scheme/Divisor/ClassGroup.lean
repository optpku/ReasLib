/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# The Weil divisor class group

The Weil divisor class group is the quotient of Weil divisors by the subgroup of principal Weil
divisors.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u}) [IsLocallyNoetherian X] [IsIntegral X]

/-- A Weil divisor is principal when its coefficients are the orders of a function-field unit. -/
def IsPrincipalWeilDivisor (D : Div(X)) : Prop :=
  ∃ f : X.functionFieldˣ,
    ∀ Z : PrimeDivisor X, D.coeff Z = X.ord (f : X.functionField) Z.genericPoint

end AlgebraicGeometry

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
