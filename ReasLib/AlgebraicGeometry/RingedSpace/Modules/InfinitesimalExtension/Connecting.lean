/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.PushoutAlong
public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.Ext
public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.Obstruction
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Complex

/-!
# Connecting maps and existence obstructions for infinitesimal extensions

The canonical splitting of a complex of first-order thickenings identifies the
connecting image of a pushed-out extension class with its existence obstruction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian (Ext)
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.IsFirstOrderThickening hiding Hom
open AlgebraicGeometry.RingedSpace.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules
namespace InfinitesimalExtension

variable {X : RingedSpace.{u}}

variable {X1 X2 X3 : RingedSpace.{u}}
variable {i1 : X ⟶ X1} {i2 : X ⟶ X2} {i3 : X ⟶ X3}
variable [IsFirstOrderThickening i1] [IsFirstOrderThickening i2]
variable [IsFirstOrderThickening i3]

end InfinitesimalExtension
end AlgebraicGeometry.RingedSpace.Modules
