/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support

/-!
# Coherent module sheaves with prescribed support

This file defines the object property and full subcategory of coherent module sheaves whose
set-theoretic support is contained in a prescribed subset.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.Coh

/-- The object property of coherent module sheaves supported on `T`. -/
def supportedOn {X : RingedSpace.{u}} (T : Set X) : ObjectProperty (RingedSpace.Coh X) :=
  (RingedSpace.moduleSupportedOn T).inverseImage
    (SheafOfModules.isCoherent X.ringCatSheaf).ι

end AlgebraicGeometry.RingedSpace.Coh

namespace AlgebraicGeometry.RingedSpace

/-- The full subcategory of coherent module sheaves supported on `T`. -/
abbrev CohSupportedOn (X : RingedSpace.{u}) (T : Set X) :=
  (Coh.supportedOn T).FullSubcategory

namespace CohSupportedOn

end CohSupportedOn

end AlgebraicGeometry.RingedSpace
