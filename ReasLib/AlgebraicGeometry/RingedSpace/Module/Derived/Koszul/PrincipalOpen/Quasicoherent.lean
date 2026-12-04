/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# Principal-open Koszul constructions and quasicoherent modules

This module re-exports the principal-open Koszul constructions, including the direct system of
Hom groups obtained by mapping a sequential inverse system into a fixed derived object. It also
re-exports the category of quasicoherent modules on a ringed space and the full subcategory of a
derived category whose objects have cohomology in a specified object property in every degree.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

end AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul
