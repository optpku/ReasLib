/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite

/-!
# Relative flatness of module sheaves on ringed spaces

This file owns the change-of-scalars module underlying relative flatness. It separates the
canonical restricted module from its target-stalk description, so results about either layer can
be used for arbitrary morphisms of ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open CategoryTheory
open SheafOfModules.RingedSite (restrictionAlong)

noncomputable section

universe u

namespace SheafOfModules

variable {X Y : RingedSpace.{u}}

/-- An `X`-module viewed by restriction of scalars along the
inverse-image structure-sheaf map of `f : X ⟶ Y`. -/
@[stacks 08KT "restricted module"]
abbrev relativeModule
    (ℱ : X.Modules) (f : X ⟶ Y) :
    RingedSpace.Modules
      { carrier := X
        presheaf := ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj Y.sheaf).presheaf
        IsSheaf := ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj Y.sheaf).2 } :=
  (restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm f)).obj ℱ

namespace IsFlatOver

end IsFlatOver

namespace IsFlatOver

end IsFlatOver

end SheafOfModules
