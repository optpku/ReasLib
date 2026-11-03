/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionsWithSupport
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Support

variable {X : Scheme.{u}}

/-- Global sections with support in a closed subset, valued in modules over the global
section ring. -/
abbrev globalSectionsFunctor (Z : Closeds X) :=
  SheafOfModules.ClosedSubset.SectionsWithSupport.ambientFunctor X.ringCatSheaf Z ⋙
    RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace

end AlgebraicGeometry.Scheme.Modules.Support
