/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect

open AlgebraicGeometry

universe u

section

variable (X : Scheme.{u}) (D : X.IdealSheafData)

variable (M : RingedSpace.ModuleDerived X.toRingedSpace)

/- Situation 38.43.1: `X` is a scheme, `D.subscheme` is an effective Cartier divisor
with ideal sheaf `D.toSubobject ⊆ 𝒪_X`, and `M` is a perfect object of `D(𝒪_X)`. -/

#check D.toSubobject

#check M

end
