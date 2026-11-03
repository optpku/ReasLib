/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.Weil
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.LocallyFinite

/-!
# Principal Weil divisors on algebraic spaces

The principal Weil divisor of a rational unit on a locally Noetherian integral
algebraic space is the locally finite sum of orders of vanishing along prime
divisors.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (X : AlgebraicSpace S)
variable [IsLocallyNoetherian X] 

end AlgebraicGeometry.AlgebraicSpace
