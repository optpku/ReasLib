/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionsWithSupport
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections

/-!
# Global sections with support on a scheme

For a fixed closed subset of a scheme, `Support.globalSectionsFunctor` sends a
sheaf of modules to its global sections that vanish on the open complement. It
first takes the subsheaf of sections with support in the closed subset and then
takes global sections, valued in modules over the scheme's global section ring.
-/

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
