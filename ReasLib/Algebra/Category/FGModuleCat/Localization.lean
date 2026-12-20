/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.SimpleModule.Basic
public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import ReasLib.Algebra.Category.FGModuleCat.Torsion

/-!
# Localization of finitely generated modules at the fraction field

The exact localization functor `FGModuleCat R ⥤ FGModuleCat (FractionRing R)`
descends uniquely through the Serre quotient by finitely generated torsion modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe v u

namespace FGModuleCat

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- The fraction field of a small ring remains small, via the surjection from pairs
`(r, s)` onto `Localization (nonZeroDivisors R)`. -/
instance instSmallFractionRing : Small.{v} (FractionRing R) :=
  small_of_surjective Localization.mkHom_surjective

variable [IsDomain R] [IsNoetherianRing R]

/-- Localization of modules, restricted from finitely generated `R`-modules, preserves
finite limits. -/
instance instPreservesFiniteLimitsLocalizedModuleFunctorUnderlying :
    PreservesFiniteLimits
      (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R) ⋙
        ModuleCat.localizedModuleFunctor.{v} (nonZeroDivisors R)) :=
  comp_preservesFiniteLimits
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))
    (ModuleCat.localizedModuleFunctor.{v} (nonZeroDivisors R))

/-- Localization of modules, restricted from finitely generated `R`-modules, preserves
finite colimits. -/
instance instPreservesFiniteColimitsLocalizedModuleFunctorUnderlying :
    PreservesFiniteColimits
      (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R) ⋙
        ModuleCat.localizedModuleFunctor.{v} (nonZeroDivisors R)) :=
  comp_preservesFiniteColimits
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))
    (ModuleCat.localizedModuleFunctor.{v} (nonZeroDivisors R))

end FGModuleCat
