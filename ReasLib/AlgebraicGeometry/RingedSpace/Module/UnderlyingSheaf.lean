/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.Abelian
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition

/-!
# Underlying additive sheaves of module sheaves

This module records the forgetful functors from module sheaves on a ringed
space to additive sheaves and presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u w w'

namespace AlgebraicGeometry.RingedSpace

/-- The forgetful functor from `𝒪_X`-modules to sheaves of abelian groups. -/
abbrev moduleUnderlyingSheaf (X : RingedSpace.{u}) :
    X.Modules ⥤ X.carrier.Sheaf AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf X.ringCatSheaf

/-- The forgetful functor from `𝒪_X`-modules to additive presheaves. -/
abbrev moduleUnderlyingPresheaf (X : RingedSpace.{u}) :
    X.Modules ⥤ X.carrier.Presheaf AddCommGrpCat.{u} :=
  moduleUnderlyingSheaf X ⋙
    sheafToPresheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}

/-- Forgetting an `𝒪_X`-module first to an additive sheaf and then to a
presheaf agrees with its canonical underlying presheaf of abelian groups. -/
noncomputable abbrev moduleUnderlyingPresheafIso (X : RingedSpace.{u}) :
    moduleUnderlyingPresheaf X ≅
      SheafOfModules.forget X.ringCatSheaf ⋙
        PresheafOfModules.toPresheaf X.ringCatSheaf.obj :=
  SheafOfModules.toSheafCompSheafToPresheafIso (R := X.ringCatSheaf)

end AlgebraicGeometry.RingedSpace
