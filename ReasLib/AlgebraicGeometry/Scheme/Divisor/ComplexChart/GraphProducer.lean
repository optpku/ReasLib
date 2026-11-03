/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Rees.Blowup
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart

/-!
# Chartwise graph modification from the given complex

For a divisor-complex chart, form the projective spectrum of the Rees algebra
of its actual product ideal. The chart scheme and its map are constructed data.
No global good-triple modification, eta localization, or localized Chern class
is selected here. Covering and gluing these charts remain separate obligations.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DivisorComplexChart

variable {Y : Scheme.{u}} {D : Y.IdealSheafData}
  {M : RingedSpace.ModuleDerived Y.toRingedSpace} 

variable {Y' : Scheme.{u}} {D' : Y'.IdealSheafData}
  {M' : RingedSpace.ModuleDerived Y'.toRingedSpace} 

variable {Y'' : Scheme.{u}} {D'' : Y''.IdealSheafData}
  {M'' : RingedSpace.ModuleDerived Y''.toRingedSpace} 

end AlgebraicGeometry.Scheme.DivisorComplexChart

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
  (p : Y ⟶ X) (D : Y.IdealSheafData)

end AlgebraicGeometry.Scheme
