/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta.QuasiIso
public import ReasLib.CategoryTheory.Localization.Lifting.Computation
import Mathlib.Tactic.CrossRefAttribute

/-!
# The derived ideal-sheaf eta functor

Complexes with degreewise monic ideal action form a localization model for the derived category.
The eta functor sends quasi-isomorphisms in this model to isomorphisms after localization, so the
standard localization lift constructs the derived eta functor together with one natural comparison
isomorphism controlling both objects and morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Derived

variable {X : RingedSpace.{u}}
variable (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))

section Invertible

end Invertible

end AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Derived
