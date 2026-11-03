/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback.AssociatedSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Normal

/-!
# Normal sheaves of effective Cartier divisors

The sheaf associated to an effective Cartier divisor restricts to the normal sheaf of its
canonical closed immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {S : Scheme.{u}}

end AlgebraicGeometry.Scheme.IdealSheafData
