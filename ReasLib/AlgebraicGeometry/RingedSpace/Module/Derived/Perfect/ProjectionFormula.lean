/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.ProjectionFormula
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Dualizable
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.LocallyFree
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula.Dualizable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection formulas for perfect complexes on ringed spaces

The ringed-space projection formula is the categorical projection formula for the canonical
derived pullback-pushforward adjunction.  Its proof-facing local models do not appear in the
public statement.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X Y : RingedSpace.{u}}

variable (f : X ⟶ Y)

variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end AlgebraicGeometry.RingedSpace.ModuleDerived

namespace SheafOfModules.IsFiniteLocallyFree

variable {X Y : AlgebraicGeometry.RingedSpace.{u}}

variable (f : X ⟶ Y)

variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end SheafOfModules.IsFiniteLocallyFree
