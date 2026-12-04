/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.DerivedBaseChange

/-!
# Ideal-sheaf annihilation and blowup cohomology

This module re-exports the universal property of blowups, cohomology sheaves of
derived modules on ringed spaces, and derived base change over affine schemes.
The ideal-sheaf quotient theory included here equips a module sheaf annihilated by
an ideal sheaf with a module structure over the quotient ring sheaf.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open Scheme.Modules
open AffineBaseModuleDerivedAdjunction
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
