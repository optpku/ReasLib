/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ClosedSubset.Derived.Supported
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace

/-!
# Derived categories of modules on closed subsets of schemes

For a closed subset of a scheme, the inverse image of the structure sheaf
makes the subset a ringed space. This module equips its category of module
sheaves with the standard unbounded derived category.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace SheafOfModules.ClosedSubset

/-- Closed-subset module sheaves use their standard unbounded derived category. -/
instance closedSubsetModulesHasDerivedCategory (X : Scheme.{u})
    (Z : TopologicalSpace.Closeds X) :
    HasDerivedCategory (SheafOfModules.{u}
      (OpenSubset.Restriction.onSite (ringSheaf X.toRingedSpace.ringCatSheaf Z))) :=
  HasDerivedCategory.standard _

end SheafOfModules.ClosedSubset

end
