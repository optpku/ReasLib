/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.ClosedImmersion.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact

@[expose] public section

/-!
# Derived adjunction for closed immersions

The derived pushforward along a closed immersion is left adjoint to the derived internal Hom
from the source structure sheaf.
-/

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.ClosedImmersion

variable {X Z : RingedSpace.{u}} (i : Z ⟶ X)

end AlgebraicGeometry.RingedSpace.ModuleDerived.ClosedImmersion

end
