/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Stalk.Generator
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier

/-!
# Stalkwise differential spans for logarithmic poles

For a scheme morphism and a stalk element representing a local equation,
`differentialSpan` sends a scalar to its multiple of the relative Kähler
differential of that equation. Its image is the cyclic submodule generated
by that differential in the stalk of the relative differentials.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.LogPole

/-- Multiplication by the relative differential of a local equation in the canonical
Kähler-differential model of the relative-differentials stalk. -/
noncomputable def differentialSpan {S X : Scheme.{u}} (f : X ⟶ S)
    (x : X) (a : X.presheaf.stalk x) :
    ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x) ⟶
      TopCat.Sheaf.RelativeDifferentials.Stalk.target
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) x :=
  @ModuleCat.ofHom (X.presheaf.stalk x) inferInstance
    (X.presheaf.stalk x)
    (TopCat.Sheaf.RelativeDifferentials.Stalk.target
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) x)
    inferInstance inferInstance inferInstance (ModuleCat.isModule _)
    (@LinearMap.toSpanSingleton (X.presheaf.stalk x)
      (TopCat.Sheaf.RelativeDifferentials.Stalk.target
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) x)
      inferInstance inferInstance (ModuleCat.isModule _)
      (CommRingCat.KaehlerDifferential.d a))

namespace IsDefined

end IsDefined

end AlgebraicGeometry.RingedSpace.DeRham.LogPole
