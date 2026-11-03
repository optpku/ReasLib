/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded

@[expose] public section

/-!
# Derived internal Hom for a closed immersion

This module compares the derived pushforward of internal Hom from the structure sheaf with
the ambient derived internal-Hom construction.
-/

open CategoryTheory
open AlgebraicGeometry
open scoped CartesianClosed

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.ClosedImmersion

variable {X Z : RingedSpace.{u}} (i : Z ⟶ X)

end AlgebraicGeometry.RingedSpace.ModuleDerived.ClosedImmersion
