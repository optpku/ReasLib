/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uX vX uY vY w

namespace RingedSite.ToposHom

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]

end RingedSite.ToposHom
