/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import ReasLib.CategoryTheory.Abelian.StructureTransport
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived

@[expose] public section

/-!
# Derived categories of modules on ringed sites

This module builds the unbounded derived category from the ordinary module category, and owns the
homotopy-level functors whose total derived functors define derived pullback and pushforward along
a morphism of ringed sites.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open SheafOfModules.RingedSite (ringedSiteModuleCategory)

noncomputable section

set_option checkBinderAnnotations false

namespace RingedSite.RingPresentation

/-- Module sheaves over a sheaf of rings have the standard unbounded derived category. -/
instance moduleHasDerivedCategory.{z, u, v, w}
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (O : Sheaf J RingCat.{w}) [UnivLE.{max u v, z}] :
    HasDerivedCategory.{max (max (max u v) w) (z + 1)} (SheafOfModules.{z} O) :=
  HasDerivedCategory.standard (SheafOfModules.{z} O)

end RingedSite.RingPresentation

namespace RingedSite.Hom

namespace RingPresentation

end RingPresentation

namespace CommRingPresentation

end CommRingPresentation

section

universe z uX vX uY vY w

end

section

universe z uX vX uY vY w

end

end RingedSite.Hom

/- The notation is scoped so ordinary ReasLib imports do not alter parsing globally.  It mirrors the
ringed-space derived-pushforward notation while pointing at the site-level canonical owner. -/
namespace RingedSiteDerived

end RingedSiteDerived

namespace RingedSite.NativeDerived

universe z u v w

end RingedSite.NativeDerived
