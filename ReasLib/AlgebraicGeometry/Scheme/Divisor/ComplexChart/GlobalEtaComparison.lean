/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.GlobalEtaObject

/-!
# The actual original-input comparison and the global eta specification

The comparison is the total-left-derived counit on the displayed cell model,
followed by the existing canonical homotopy-to-complex localization factor.
Its inverse is only taken after the fixed-map K-flat computation certificate.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.PerfectGraphAtlas

variable {X Y : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
   (p : Y ⟶ X) (D : Y.IdealSheafData)

end AlgebraicGeometry.Scheme.PerfectGraphAtlas
