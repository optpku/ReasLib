/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Cohen-Macaulay modules on regular schemes

This file relates Cohen-Macaulay coherent modules of full support to finite locally free modules
on regular schemes.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [Scheme.Regular X]
variable (ℱ : X.Modules) [ℱ.IsCoherent]

namespace CohenMacaulay

end CohenMacaulay

end AlgebraicGeometry.Scheme.Modules
