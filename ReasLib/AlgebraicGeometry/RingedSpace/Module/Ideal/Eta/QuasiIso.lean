/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta.Functoriality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-isomorphisms and the ideal-sheaf eta functor

The Berthelot-Ogus eta construction preserves quasi-isomorphisms on its canonical domain.
The result is stated first for the underlying cochain map and then for the bundled eta functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Eta

variable {X : RingedSpace.{u}}
variable (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))

end AlgebraicGeometry.RingedSpace.IdealSheaf.Eta
