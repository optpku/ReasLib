/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatLift
public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.Torsor

/-!
# Ext-valued differences of flat lifts

Flat lift classes map canonically to infinitesimal extension classes. For a strict
morphism of first-order thickenings, a flat reduction and one flat lift make this
comparison bijective. Baer difference then gives the intrinsic principal
homogeneous space description in terms of Ext¹.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u w

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom]
  [IsFirstOrderThickening U.hom]
variable {g : T ⟶ U} {F : T.left.Modules}

end AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift
