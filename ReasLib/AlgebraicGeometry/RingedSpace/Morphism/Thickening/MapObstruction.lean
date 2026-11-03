/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Extension.Obstruction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Thickening.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Lift

/-!
# Relative obstruction to lifting module maps

For a strict morphism of first-order thickenings, modules flat over the thickened
base have canonical source-ideal extensions. The Baer difference for the endpoint
maps `φ` and `1 ⊗ φ` defines an Ext-one class which vanishes exactly when `φ` lifts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Hom.ModuleExtension
open AlgebraicGeometry.RingedSpace.Hom.ModuleMap (Lift)
open CategoryTheory.Abelian (Ext)
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom] [IsFirstOrderThickening U.hom]
variable (g : T ⟶ U)

variable [HasExt.{u} T.left.Modules]

end AlgebraicGeometry.RingedSpace.Thickening.Hom
