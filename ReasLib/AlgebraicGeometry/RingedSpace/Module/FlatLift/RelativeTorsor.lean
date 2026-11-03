/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening.FlatLift.Obstruction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatLift.Torsor

/-!
# Relative Ext-valued differences of flat lifts

The canonical ideal comparison transports differences of flat lift classes to
Ext¹ with pulled-back base-ideal coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian (Ext)
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Modules
open AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom]
  [IsFirstOrderThickening U.hom] {g : T ⟶ U} {F : T.left.Modules}

end AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift
