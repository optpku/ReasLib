/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta

/-!
# Functoriality of the ideal-sheaf eta complex

The kernel-cokernel construction of `IdealSheaf.Eta.complex` is natural in the input complex.
This file exposes the degreewise maps and packages them as a functor on the canonical full
subcategory `IdealSheaf.Eta.Domain I`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Eta

variable {X : RingedSpace.{u}}
variable (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))

variable {K L M : CochainComplex X.Modules ℤ}

end AlgebraicGeometry.RingedSpace.IdealSheaf.Eta
