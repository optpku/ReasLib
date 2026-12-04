/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.Derived

/-!
# Imports for vanishing in principal-open Čech cohomology

This module brings together cohomology sheaves of derived modules on ringed
spaces and the derived principal-open Čech interface on schemes. The imports
provide the cohomology sheaf in each degree, the maps induced on those
sheaves, and the common closed zero locus of a finite family of global
sections for use in support and vanishing questions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.ModuleDerived
open SheafOfModules.ClosedSubset.SupportedDerived

noncomputable section

universe u

namespace AlgebraicGeometry.ClosedSubset

end AlgebraicGeometry.ClosedSubset

end
