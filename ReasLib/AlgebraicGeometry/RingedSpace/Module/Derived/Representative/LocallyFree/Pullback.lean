/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.LocallyFree
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.KFlat.BoundedAbove
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.KFlat.Pullback

/-!
# Pullback of locally bounded finite locally free representatives

Derived pullback preserves the existence of a global cochain-complex representative which is
locally bounded in both directions and termwise finite locally free.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace
