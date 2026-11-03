/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.Algebra.Module.ProjectiveFactorIdeal
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.DerivedBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace

@[expose] public section

open CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite SheafOfModules.RingedSite.IdealSheaf
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
