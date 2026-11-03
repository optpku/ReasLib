/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.CotangentInverseImage
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InverseImage
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Comparison of inverse images on opens sites

The internal-ring construction of inverse image is compared with the chosen
ring-valued and module-valued inverse images on the sites of open subsets.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite

set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.OpensInverseImage

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

end AlgebraicGeometry.RingedSpace.OpensInverseImage
