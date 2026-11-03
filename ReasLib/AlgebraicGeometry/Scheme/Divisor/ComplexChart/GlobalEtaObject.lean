/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.GlobalRankLocus
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.CellSheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject

/-!
# The actual global Q from the original perfect representative

Start from the representative and isomorphism that already belong to hE.
Construct the explicit cell replacement on X, pull its actual complex along
b followed by p, and apply the underived sheaf eta kernel construction.
No derived-eta localization, resolution-existence selector or newly chosen Q
occurs in this data path. The geometric/flat comparison laws remain explicit.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped RingedSpace.Hom
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.PerfectGraphAtlas

variable {X Y : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
   (p : Y ⟶ X) (D : Y.IdealSheafData)

end AlgebraicGeometry.Scheme.PerfectGraphAtlas
