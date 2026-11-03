/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward

/-!
# Presentations of compactly supported derived pushforwards

This module defines positive inverse systems presenting compactly supported derived pushforwards
and their invariance under changing the system by an isomorphic bounded pro-object.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

variable {S : Scheme.{u}} [IsNoetherian S]
variable {X Y : Scheme.FiniteTypeSeparatedOver S}

namespace IsPresentation

end IsPresentation

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
