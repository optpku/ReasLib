/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat.Point
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived internal Hom on stalks

The derived stalk comparison is the canonical internal-Hom comparison for derived pullback along
the point inclusion.  Its flatness is canonical and is inferred from the point.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.modulePullbackDerived.InternalHom.Stalk

variable {X : RingedSpace.{u}} (x : X)
variable [MonoidalCategory (ModuleDerived X)] [MonoidalClosed (ModuleDerived X)]
variable [MonoidalCategory (ModuleDerived (pointRingedSpace x))]
variable [MonoidalClosed (ModuleDerived (pointRingedSpace x))]

end AlgebraicGeometry.RingedSpace.modulePullbackDerived.InternalHom.Stalk
