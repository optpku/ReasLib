/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived pushforward of modules on ringed spaces

This module owns the cochain-level and unbounded derived direct-image functors for morphisms of
ringed spaces, together with their canonical comparison maps.  The independent `RΓ` API lives in
`Derived.GlobalSections`.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory
open Opposite
open TopologicalSpace
open AlgebraicGeometry
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/-- The cochain-level pushforward functor followed by localization to the derived category. -/
abbrev modulePushforwardToDerived {X Y : RingedSpace.{u}} (f : X ⟶ Y) [(pushforward f).Additive] :
    CochainComplex X.Modules ℤ ⥤ DerivedCategory Y.Modules :=
  Functor.RightDerived.Cochain.toDerived (pushforward f)

namespace opensRingedSiteHom.DerivedPushforward

namespace Composition

end Composition
end opensRingedSiteHom.DerivedPushforward

namespace moduleDerivedPushforward

end moduleDerivedPushforward

end AlgebraicGeometry.RingedSpace
namespace RingedSpaceDerivedPushforward

scoped notation:max "R(" f ")_*" =>
  AlgebraicGeometry.RingedSpace.moduleDerivedPushforward f

end RingedSpaceDerivedPushforward
