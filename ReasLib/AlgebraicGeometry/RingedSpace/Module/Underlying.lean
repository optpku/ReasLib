/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.UnderlyingSheaf

/-!
# Underlying additive sheaves of modules on closed subsets

This module records the forgetful functor from modules over a restricted
structure sheaf to additive sheaves on the corresponding closed subset.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u w w'

namespace AlgebraicGeometry.RingedSpace

/-- The forgetful functor from modules over the restricted structure sheaf on
`Z ⊆ X` to sheaves of abelian groups on `Z`. -/
abbrev closedSubsetModuleUnderlyingSheaf (X : RingedSpace.{u}) (Z : Set X) :
    ClosedSubset.Modules X Z ⥤ (TopCat.of Z).Sheaf AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf (ClosedSubset.ringCatSheaf X Z)

end AlgebraicGeometry.RingedSpace
