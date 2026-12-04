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

/-!
# Blowup cohomology and ideal quotients

This module re-exports the blowup universal property, ideal sheaves and their quotients,
and the comparison maps for derived module cohomology under affine base change. It also
makes available the module-theoretic tools for factoring maps through ideals.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite SheafOfModules.RingedSite.IdealSheaf
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
