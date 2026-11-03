/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InverseSystem.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.InverseSystem

/-!
# A cohomological criterion for Deligne systems

This module characterizes bounded positive inverse systems that present the pro-object of a
Deligne system in terms of their stagewise cohomology systems.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived

open AlgebraicGeometry.Scheme.Modules

variable {X U : Scheme.{v}} {j : U ⟶ X}
variable [IsNoetherian X] [IsNoetherian U] [IsOpenImmersion j]

end AlgebraicGeometry.Scheme.ModuleDerived
