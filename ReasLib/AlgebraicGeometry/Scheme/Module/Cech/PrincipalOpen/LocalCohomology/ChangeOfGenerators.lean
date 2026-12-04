/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.LinearAlgebra.Determinant
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.LocalCohomology

/-!
# Imports for changing generators in principal-open Čech cohomology

This module collects the principal-open Čech local cohomology interface
alongside ideal sheaves on schemes and determinants of linear endomorphisms.
These are the ingredients for comparing constructions associated with
different families of generators.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace SheafOfModules.ClosedSubset

noncomputable section

universe u

namespace ModuleCech.LocalCohomology

variable {X : Scheme.{u}}

end ModuleCech.LocalCohomology

end
