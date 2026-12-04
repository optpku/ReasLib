/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ExtensionByZero
public import ReasLib.CategoryTheory.Pro.Presentation

/-!
# Proper pushforward and Deligne systems

This module re-exports derived pushforward along proper morphisms, Deligne
systems for extension by zero, and presentations of pro-objects. The
pushforward setting is a proper morphism between Noetherian schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

variable {X Y : Scheme.{v}} (f : X ⟶ Y)
variable [IsNoetherian X] [IsNoetherian Y] [IsProper f]

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem
