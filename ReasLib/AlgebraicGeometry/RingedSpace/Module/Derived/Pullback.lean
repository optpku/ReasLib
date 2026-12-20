/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Localization.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.DerivedCategory.Functor.CellModel
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

/-!
# Derived pullback of modules on ringed spaces

This module owns the homotopy-level inverse-image functor and its unbounded total left derived
functor for morphisms of ringed spaces.
-/

open CategoryTheory
open ComplexShape
open AlgebraicGeometry
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/-- The quasi-isomorphisms used to localize the homotopy category of module sheaves on a ringed
space. -/
abbrev ModuleQis (X : RingedSpace.{u}) :=
  HomotopyCategory.quasiIso (RingedSpace.Modules X) (up ℤ)

/-- The homotopy-to-derived functor induced by module pullback along a morphism of ringed spaces.
-/
abbrev modulePullbackToDerived {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [(pullback f).Additive] :
    HomotopyCategory (RingedSpace.Modules Y) (up ℤ) ⥤
      DerivedCategory (RingedSpace.Modules X) :=
  Functor.Homotopy.toDerived (pullback f)

namespace ModulePullbackCells

end ModulePullbackCells

namespace OpensModulePullbackCells

end OpensModulePullbackCells

/-- The unbounded derived pullback functor `Lf^*` on module sheaves over ringed spaces. -/
noncomputable def modulePullbackDerived
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryWithHomology (RingedSpace.Modules X)]
    [CategoryWithHomology (RingedSpace.Modules Y)]
    [(pullback f).Additive]
    [Functor.HasLeftDerivedFunctor (modulePullbackToDerived f) (ModuleQis Y)] :
    DerivedCategory (RingedSpace.Modules Y) ⥤ DerivedCategory (RingedSpace.Modules X) :=
  (modulePullbackToDerived f).totalLeftDerived DerivedCategory.Qh (ModuleQis Y)

namespace modulePullbackDerived

end modulePullbackDerived

end AlgebraicGeometry.RingedSpace

namespace RingedSpaceDerivedPullback

/-- Notation for unbounded derived pullback on modules over a ringed space. -/
scoped notation:max "L(" f ")" "^*" =>
  AlgebraicGeometry.RingedSpace.modulePullbackDerived f

end RingedSpaceDerivedPullback
