/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

/- Lemma 20.50.8 (1): an object of `D(𝒪_X)` admitting a source-convention left dual,
represented in Mathlib by `IsRightDualizable`, is perfect. -/

/- Explicit source-order pairing data imply the same perfectness statement. -/

section Closed

/- Lemma 20.50.8 (2): a chosen source-convention left dual is canonically isomorphic to
the closed-monoidal dual constructed in Example 20.50.7. -/

end Closed

end AlgebraicGeometry.RingedSpace.ModuleDerived
