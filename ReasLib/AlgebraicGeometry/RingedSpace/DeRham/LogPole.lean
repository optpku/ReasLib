/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Module.IdealPower.Torsion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import ReasLib.Algebra.Category.Ring.Sheaf.Point
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalSectionMul.Unit
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Tensor
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed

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
