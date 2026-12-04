/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Cohomology.FiniteFreeLocus

/-!
# Finite locally free cohomology and perfectness

This module re-exports the API for finite locally free cohomology sheaves of
derived modules. It also re-exports the perfectness API for derived modules on
ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

variable {X : RingedSpace.{u}}
variable {E : ModuleDerived X}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}
variable {E : ModuleDerived X}

end AlgebraicGeometry.RingedSpace.ModuleDerived
