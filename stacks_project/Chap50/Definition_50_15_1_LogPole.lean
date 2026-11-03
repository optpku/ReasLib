/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.LogPole
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Stalk.Generator
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.LogPole

/- The promoted declarations remain available through this compatibility module. -/
#check (AlgebraicGeometry.RingedSpace.DeRham.LogPole.differentialSpan :
  ∀ {S X : Scheme.{u}} (f : X ⟶ S) (x : X) (a : X.presheaf.stalk x),
    ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x) ⟶
      TopCat.Sheaf.RelativeDifferentials.Stalk.target
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) x)

end AlgebraicGeometry.RingedSpace.DeRham.LogPole
