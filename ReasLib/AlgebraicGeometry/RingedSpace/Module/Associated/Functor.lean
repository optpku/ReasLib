/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Module sheaves associated to modules over global scalars

For `alpha : R →+* Γ(X, O_X)`, the associated-module functor is pullback from the ringed point
classified by `alpha`. This file owns the canonical functor and its objects.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

end AlgebraicGeometry.RingedSpace.Module.Associated
