/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.KoszulRegular
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubset.KoszulRegular
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.Derived

/-!
# Čech complexes for Koszul-regular families

This module re-exports the algebraic Čech complexes for finite Koszul-regular
families, including their tensor comparison and concentration of cohomology
in the top degree. On the scheme side it exports Koszul regularity for
equations defining closed subsets and the derived principal-open Čech
interfaces for cohomology supported on the common zero locus.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.ModuleDerived
open SheafOfModules.ClosedSubset.SupportedDerived

noncomputable section

universe u

end
