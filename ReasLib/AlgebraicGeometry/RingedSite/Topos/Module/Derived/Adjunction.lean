/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction

/-!
# Imports for derived module adjunctions on ringed topoi

This module gathers the pullback–pushforward adjunction for sheaves of modules on
ringed topoi and the corresponding derived pullback and pushforward constructions.
It also re-exports categorical machinery for adjunctions on homotopy categories and
for restricting derived adjunctions.
-/

@[expose] public section

open CategoryTheory ComplexShape

universe uX vX uY vY w

namespace RingedSite.ToposHom

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

end RingedSite.ToposHom

namespace RingedSite.ToposHom.NativeDerived

end RingedSite.ToposHom.NativeDerived
