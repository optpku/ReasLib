/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Module.ClosedImmersion.Exact

/-!
# Exact sequences of effective Cartier divisors

Regular sections of invertible module sheaves and effective Cartier divisors determine canonical
short exact sequences of module sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

namespace IdealSheafData

end IdealSheafData

end AlgebraicGeometry.Scheme
